We check which parts of the influence function disappear under correct
specification. We compare the standard deviation of the centered
augmented score with that of the full derivative. Their ratio determines
the limiting coverage of the interval in `aipw1`.

## Calculation

Let’s give one row a little more weight, keeping the sum at one. We run
the logit on Z and least squares on X in each arm. We can follow the
change through each outcome fit and separately through the logit. Notice
the signs on differentiating through the logit. Even though we subtract
the control mean we get the same sign for both arms.

    calculate <- function(X,Z,a,y,freq) {
      fit <- glm.fit(Z,a,weights=freq,family=quasibinomial(),
                     control=glm.control(epsilon=1e-14,maxit=100))
      p <- fit$fitted.values
      stopifnot(fit$converged,all(p>0 & p<1),abs(sum(freq)-1)<1e-12)
      H <- crossprod(Z,(freq*p*(1-p))*Z)
      arm <- function(k) {
        A <- as.numeric(a==k)
        e <- if (k==1) p else 1-p
        b <- lm.wfit(X,y,freq*A)$coefficients
        pred <- drop(X%*%b)
        r <- y-pred
        residual <- (A/e)*r
        G <- crossprod(X,(freq*A)*X)
        imbalance <- crossprod(X,freq*(1-A/e))
        ols <- A*r*drop(X%*%solve(G,imbalance))
        g <- crossprod(Z,freq*(1-e)*residual)
        list(row=pred+residual,ols=ols,g=g)
      }
      tr <- arm(1)
      co <- arm(0)
      tau <- tr$row-co$row
      theta <- sum(freq*tau)
      raw <- tau-theta
      ols <- tr$ols-co$ols
      logit <- -(a-p)*drop(Z%*%solve(H,tr$g+co$g))
      list(theta=theta,raw=raw,ols=ols,logit=logit,full=raw+ols+logit)
    }

    check <- function(X,Z,a,y,w,fit,index,h) {
      perturb <- function(i) {
        v <- as.numeric(seq_along(w)==i)-w
        plus <- calculate(X,Z,a,y,w+h*v)$theta
        minus <- calculate(X,Z,a,y,w-h*v)$theta
        (plus-minus)/(2*h)
      }
      approx <- vapply(index,perturb,numeric(1))
      max(abs(approx-fit$full[index]))
    }

## Three finite populations

Take X equal to −1, 0 or 1 with equal chances. Given X draw a Bernoulli
A. We used X for the control mean and 1 + 2X for the treated mean. To
get the outcome model wrong we just added 2X² to the latter. We add
independent noise of −1 or 1 with equal probabilities. The treatment
probabilities are (0.25, 0.5, 0.75) under correct logistic specification
and (0.1, 0.8, 0.4) otherwise. Both regressions use an intercept and X.
We enumerate all twelve records in each population and perturb each mass
in turn. The coverage column evaluates the Gaussian limit using the
population standard deviations.

    population <- function(propensity,means) {
      tab <- expand.grid(x=-1:1,a=0:1,error=c(-1,1))
      x <- tab$x
      a <- tab$a
      X <- Z <- cbind(1,x)
      prob <- if (propensity) c(.25,.5,.75) else c(.1,.8,.4)
      w <- ifelse(a==1,prob[x+2],1-prob[x+2])/6
      m1 <- 1+2*x+2*x^2*(!means)
      y <- ifelse(a==1,m1,x)+tab$error
      truth <- sum(w*(m1-x))
      fit <- calculate(X,Z,a,y,w)
      error <- check(X,Z,a,y,w,fit,seq_along(w),1e-6)
      rms <- function(v) sqrt(sum(w*v^2))
      raw <- rms(fit$raw)
      full <- rms(fit$full)
      stopifnot(abs(truth-fit$theta)<1e-10,abs(sum(w*fit$full))<1e-10,
                (rms(fit$ols)<1e-10)==propensity,
                (rms(fit$logit)<1e-10)==means,error<1e-7)
      c(target=truth,OLS=rms(fit$ols),logit=rms(fit$logit),
        raw=raw,full=full,coverage=2*pnorm(1.96*raw/full)-1,error=error)
    }
    result <- rbind(both=population(TRUE,TRUE),
                    propensity=population(TRUE,FALSE),
                    outcomes=population(FALSE,TRUE))
    print(round(result[,1:6],6))

    ##              target      OLS   logit      raw     full coverage
    ## both       1.000000 0.000000 0.00000 2.357023 2.357023 0.950004
    ## propensity 2.333333 0.000000 0.80884 2.895207 2.779928 0.958777
    ## outcomes   1.000000 0.332598 0.00000 2.206752 2.276321 0.942580

    print(max(result[,"error"]))

    ## [1] 8.109824e-10

## Smoking and birthweight

First we checked we could get back the result in the book with
interactions and the default logit. Then we ran the two outcome
regressions separately and tightened the tolerance in the logit. To
check the derivatives we picked out 20 equally spaced observations and
also the one with the largest influence in absolute value. We varied
their weights one at a time.

    d <- haven::read_dta("~/projects/books/causal_econometrics_guide/cattaneo2.dta")
    a <- as.numeric(d$mbsmoke)
    y <- as.numeric(d$bweight)
    n <- length(a)
    stopifnot(n==4642,sum(a)==864)
    mu <- lm(bweight~mbsmoke*(prenatal1+mmarried+mage+fbaby),data=d)
    ps <- glm(mbsmoke~mmarried+mage+fbaby+medu,data=d,family=binomial())
    m1 <- predict(mu,transform(d,mbsmoke=1))
    m0 <- predict(mu,transform(d,mbsmoke=0))
    p <- fitted(ps)
    tau <- m1+a*(y-m1)/p-m0-(1-a)*(y-m0)/(1-p)
    X <- model.matrix(~prenatal1+mmarried+mage+fbaby,d)
    Z <- model.matrix(~mmarried+mage+fbaby+medu,d)
    w <- rep(1/n,n)
    fit <- calculate(X,Z,a,y,w)
    interval <- function(estimate,score) {
      se <- sd(score)/sqrt(n)
      c(estimate=estimate,se=se,lo=estimate-1.96*se,hi=estimate+1.96*se)
    }
    tab <- rbind(chapter=interval(mean(tau),tau),
                 separate=interval(fit$theta,fit$raw),
                 corrected=interval(fit$theta,fit$full))
    print(tab)

    ##            estimate       se        lo        hi
    ## chapter   -233.7737 23.30184 -279.4454 -188.1021
    ## separate  -233.7737 23.30184 -279.4454 -188.1021
    ## corrected -233.7737 24.56286 -281.9170 -185.6305

    index <- unique(c(round(seq(1,n,length.out=20)),which.max(abs(fit$full))))
    error <- check(X,Z,a,y,w,fit,index,1e-7)
    print(c(records=length(index),error=error))

    ##      records        error
    ## 2.100000e+01 1.769838e-06

    stopifnot(max(abs(tab[1,]-tab[2,]))<1e-5,abs(mean(fit$full))<1e-6,
              error<1e-3)

Why bother with the finite populations when we have all these birth
records? In the former we know when each correction should cancel. With
the births we can check the calculation but we don’t know which models
we got right in the population.

## Bootstrap of the full procedure

We also took the very same 999 resamples of births we used for IPWRA.
Dividing the number of times we got a given record by the sample size we
have its frequency. We ran the logit and both least squares regressions
again with these frequencies every time. We give the bootstrap standard
deviation and the percentile interval both interpolating as in R and
just taking the 25th and 975th estimates in order.

    set.seed(6402)
    rows <- replicate(999,sample.int(n,replace=TRUE),simplify=FALSE)
    refit <- function(i) calculate(X,Z,a,y,tabulate(i,nbins=n)/n)$theta
    draws <- unlist(parallel::mclapply(rows,refit,mc.cores=6))
    stopifnot(is.numeric(draws),length(draws)==999,all(is.finite(draws)))
    s <- sort(draws)
    interpolated <- quantile(s,c(.025,.975),names=FALSE)
    manual <- c((s[25]+19*s[26])/20,(19*s[974]+s[975])/20)
    stopifnot(max(abs(interpolated-manual))<1e-10)
    print(c(se=sd(draws)))

    ##       se
    ## 23.98729

    print(rbind(interpolated,ranks=s[c(25,975)]))

    ##                   [,1]      [,2]
    ## interpolated -282.0861 -188.6611
    ## ranks        -282.7508 -188.5692
