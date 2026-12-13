We reproduce the LaLonde estimate in the `lm-weightit` chunk of
`matching.qmd`. We ask how much the estimated variance changes when each
sample supplies its own distribution of treated covariates. We also
check whether estimating the weights contributes to the first derivative
for this regression.

## Package calculation

We use the 614 LaLonde observations distributed with MatchIt. The
outcome is earnings in 1978. We balance age, schooling, race, marriage,
absence of a high school diploma, and earnings in 1974 and 1975. The
same regressors enter a fully interacted linear outcome model. The
reported predictions average over the 185 treated participants.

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

The contrast vector L holds the treated averaging rows fixed. WeightIt
computes the covariance of the fitted coefficients and includes the
estimating equations for the weights in its default asymptotic
calculation. The HC0 option holds the weights fixed as well.

## Separate contributions

We standardize the nonconstant columns to improve conditioning. This
preserves the column space. We use an intercept in the exponential tilt,
with the control weights normalized to the treated total. Newton updates
solve the balance equations. We measure errors in the standardized
coordinates.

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

The contributions include the factor 1/n. We use the square root of the
sum of their squares, with no degrees-of-freedom correction. The treated
regression residual is orthogonal to the fitted contrasts and to the
intercept. This makes the cross product vanish. The second interval
concerns the population treated distribution under repeated independent
sampling.

## All 614 perturbations

For each record we move a fraction h of total mass toward that record
and repeat with −h. We refit the arm models each time. We compare fixed
averaging rows with estimated or fixed weights, then update the
averaging rows too. For the moving target we subtract the original
fitted contrast averaged over each new treated distribution. We report
maximum absolute errors for the derivatives per unit of added
probability mass, before dividing by n.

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

We check the population target under each specification. The covariate
takes values −1, 0 and 1 with equal probability. Treatment is Bernoulli
given the covariate. The treated conditional mean is twice the covariate
plus one. In the first population the control mean equals the covariate
and the treatment probabilities are 0.1, 0.8 and 0.4. In the second the
control mean is quadratic and the treatment probabilities are 0.25, 0.5
and 0.75. We balance an intercept and the covariate. We enumerate the
conditional means because the point estimates depend only on those
means.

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

The two populations illustrate identification. The LaLonde calculation
checks the fitted formulas. Population specification, causal
identification and finite-sample coverage remain separate questions.
