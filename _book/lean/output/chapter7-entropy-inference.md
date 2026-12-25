We reproduce the LaLonde estimate in the `lm-weightit` chunk of
`matching.qmd`. We ask how much the estimated variance changes when each
sample supplies its own distribution of treated covariates. We also
check whether estimating the weights contributes to the first derivative
for this regression.

## Package calculation

Suppose we want the effect on 1978 earnings for the 185 people who
participated. We have 614 observations in the LaLonde data in MatchIt.
Let’s balance age, schooling, race, marriage, no high school diploma and
earnings in 1974 and 1975. I used the same variables in the linear
outcome regression interacting each with treatment. I only averaged the
predictions for the 185.

    library(MatchIt)
    library(WeightIt)
    library(marginaleffects)
    print(sapply(c("MatchIt","WeightIt","marginaleffects"),function(x) as.character(packageVersion(x))))

    ##         MatchIt        WeightIt marginaleffects
    ##         "4.7.2"         "2.0.0"        "0.32.0"

    f <- treat ~ age + educ + race + married + nodegree + re74 + re75
    w <- weightit(f,data=lalonde,estimand="ATT",method="ebal")
    out <- re78 ~ treat * (age + educ + race + married + nodegree + re74 + re75)
    fit <- lm_weightit(out,data=lalonde,weightit=w)
    s <- avg_comparisons(fit,variables="treat",newdata=subset(lalonde,treat==1))
    stopifnot(fit$vcov_type=="asympt")
    print(as.data.frame(s)[,c("estimate","std.error","conf.low","conf.high","p.value")])

    ##   estimate std.error  conf.low conf.high    p.value
    ## 1 1273.262  770.1546 -236.2135  2782.737 0.09827901

    M <- model.matrix(out,transform(lalonde,treat=1))-
         model.matrix(out,transform(lalonde,treat=0))
    L <- colMeans(M[lalonde$treat==1,])
    direct <- function(fit) sqrt(drop(L%*%vcov(fit)%*%L))
    frozen <- lm_weightit(out,data=lalonde,weightit=w,vcov="HC0")
    print(c(estimated_weights=direct(fit),fixed_weights=direct(frozen)),digits=10)

    ## estimated_weights     fixed_weights
    ##       770.1545315       770.1545314

    stopifnot(abs(direct(fit)-s$std.error)<.001)

Did we allow for the fact that we had to estimate the weights? In the
default asymptotic covariance for the coefficients WeightIt includes the
equations for the weights. With HC0 I could have handed it the weights.
Either way we are taking the 185 rows in L as given.

## Separate contributions

I kept the constant and standardized the other columns just once to
improve conditioning. We still span the same space. I put a constant in
the exponential tilt too and made the control weights add up to the
number treated. I took Newton steps to get balance and checked the
errors in the new units.

    X <- cbind(1,scale(model.matrix(f,lalonde)[,-1]))
    A <- lalonde$treat
    Y <- lalonde$re78
    n <- length(A)
    q <- rep(1/n,n)
    nt <- sum(A)
    stopifnot(n==614,nt==185)
    b0 <- lm.fit(X[A==0,],log(w$weights[A==0]))$coefficients
    balance <- function(freq,b=b0) {
      for (j in 1:25) {
        control <- (1-A)*exp(drop(X%*%b))
        score <- crossprod(X,freq*(control-A))
        if (max(abs(score))<1e-14) break
        gram <- crossprod(X,(freq*control)*X)
        b <- b-drop(solve(gram,score))
      }
      stopifnot(max(abs(score))<1e-13)
      list(b=b,control=control)
    }
    base <- balance(q)
    control <- base$control
    stopifnot(max(abs(control-(1-A)*w$weights))<1e-7)
    predict_arm <- function(weights) drop(X%*%lm.wfit(X,Y,weights)$coefficients)
    m1 <- predict_arm(q*A)
    m0 <- predict_arm(q*control)
    gap <- m1-m0
    theta <- sum(A*gap)/nt
    weighted <- sum((A-control)*Y)/nt
    fixed <- (A*(Y-m1)-control*(Y-m0))/nt
    mix <- A*(gap-theta)/nt
    full <- fixed+mix
    se <- function(x) sqrt(sum(x^2))
    stopifnot(abs(theta-weighted)<1e-7,abs(theta-s$estimate)<1e-6,
              abs(se(fixed)-s$std.error)<.001,abs(se(fixed)-direct(frozen))<.001,
              abs(sum(fixed*mix))<1e-7,abs(sum(full))<1e-7)
    print(c(estimate=theta,weighted=weighted,cross=sum(fixed*mix)),digits=10)

    ##        estimate        weighted           cross
    ## 1.273261814e+03 1.273261814e+03 7.911449273e-12

    ci <- function(v) c(SE=se(v),lo=theta-qnorm(.975)*se(v),hi=theta+qnorm(.975)*se(v))
    print(rbind(fixed_rows=ci(fixed),updated_rows=ci(full)),digits=9)

    ##                      SE          lo         hi
    ## fixed_rows   770.154531 -236.213330 2782.73696
    ## updated_rows 789.744800 -274.609551 2821.13318

    print(c(composition=se(mix),variance_share=sum(mix^2)/sum(full^2)))

    ##    composition variance_share
    ##   174.81088950     0.04899631

I’ve already included 1/n in each contribution so I just square them,
add up and take the square root. I don’t adjust degrees of freedom. Why
did we lose the cross product? The treated residuals are orthogonal both
to the fitted contrasts and to the constant. In the second interval we
draw independently each time and want the average over the treated in
the population.

## All 614 perturbations

What if I put a little more weight on you? I moved h of the mass toward
your row, then tried −h, refitting both arm regressions each time. First
I kept the averaging rows fixed both with and without estimating the
weights. Then I changed those rows too. For the moving target I
subtracted the old fitted contrast averaged over the new treated
distribution. I tried everybody and give the largest absolute errors per
unit mass before dividing by n.

    refit <- function(freq) {
      new_control <- balance(freq,base$b)$control
      pred <- predict_arm(freq*A)
      change <- pred-predict_arm(freq*new_control)
      constant <- pred-predict_arm(freq*control)
      c(fixed_rows=sum(q*A*change)/sum(q*A),
        fixed_both=sum(q*A*constant)/sum(q*A),
        updated_rows=sum(freq*A*change)/sum(freq*A),
        moving_target=sum(freq*A*(change-gap))/sum(freq*A),
        difference_of_means=sum(freq*(A-new_control)*Y)/sum(freq*A))
    }
    errors <- parallel::mclapply(seq_len(n),function(i) {
      v <- as.numeric(seq_len(n)==i)-q
      h <- 1e-7
      numerical <- (refit(q+h*v)-refit(q-h*v))/(2*h)
      numerical-n*c(fixed[i],fixed[i],full[i],fixed[i],full[i])
    },mc.cores=6)
    stopifnot(all(vapply(errors,is.numeric,logical(1))))
    err <- apply(abs(do.call(rbind,errors)),2,max)
    print(err)

    ##          fixed_rows          fixed_both        updated_rows       moving_target
    ##        7.525875e-05        7.025792e-05        7.678865e-05        7.592977e-05
    ## difference_of_means
    ##        2.469521e-04

    stopifnot(all(err<.01))

## Two finite populations

Why bother drawing outcomes here? We only need the conditional means to
get the point estimates. Give the covariate the values −1, 0 and 1
equally often. Given the covariate we have a Bernoulli treatment. For
the treated I doubled the covariate and added one for the mean. For the
controls I just used the covariate. I treated with probabilities 0.1,
0.8 and 0.4 respectively. Then I tried a quadratic mean for the controls
and used 0.25, 0.5 and 0.75 instead. In each case I balanced just a
constant and the covariate and checked against the population effect.

    population <- function(prob,mu0) {
      x <- -1:1
      X <- cbind(1,x)
      b <- c(0,0)
      for (j in 1:25) {
        control <- (1-prob)*exp(drop(X%*%b))
        score <- crossprod(X,control-prob)
        if(max(abs(score))<1e-14) break
        b <- b-drop(solve(crossprod(X,control*X),score))
      }
      mu1 <- 1+2*x
      att <- sum(prob*(mu1-mu0))/sum(prob)
      estimate <- sum(prob*mu1-control*mu0)/sum(prob)
      stopifnot(max(abs(score))<1e-13,abs(estimate-att)<1e-12)
      c(target=att,estimate=estimate)
    }
    print(rbind(control_mean=population(c(.1,.8,.4),-1:1),
                log_odds=population(c(.25,.5,.75),(-1:1)^2)))

    ##                target estimate
    ## control_mean 1.230769 1.230769
    ## log_odds     1.000000 1.000000

We know what to expect in these two populations. Which one do we have in
the LaLonde data, if either? All I can check there is my arithmetic. I
still have to justify the specifications, argue identification and say
why I expect to cover in a sample this size.