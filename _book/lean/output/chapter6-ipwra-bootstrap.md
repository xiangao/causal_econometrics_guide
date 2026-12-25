How much difference does it make that we had to fit the weights? We’ll
start with two finite populations where we can check the influence
calculation by hand. Then we can get the percentile interval for
birthweight back and try the interpolation rule in the Gaussian limit.

## Two finite populations

We used −1, 0 and 1 equally often for X. Given X we have a Bernoulli
treatment. Add an independent error of −1 or 1 with equal probabilities
to the mean for the arm. In the control arm we used X for the mean. We
fit just a constant and X in both regressions. This gives us only twelve
possible observations. We changed the mass on each in turn and fitted
the regressions again.

How do we get just the logit right? Use smoking probabilities 1/4, 1/2
and 3/4 and put 1 + 2X + 2X² in for the treated mean. To get just the
outcome regression right we took out the square, leaving 1 + 2X, and
changed the probabilities to 0.1, 0.8 and 0.4.

    check_population <- function(propensity_correct) {
      tab <- expand.grid(x=-1:1,a=0:1,error=c(-1,1))
      x <- tab$x
      a <- tab$a
      Z <- X <- cbind(1,x)
      prob <- if (propensity_correct) c(.25,.5,.75) else c(.1,.8,.4)
      w <- ifelse(a==1,prob[x+2],1-prob[x+2])/6
      m1 <- 1+2*x+2*x^2*propensity_correct
      y <- ifelse(a==1,m1,x)+tab$error
      truth <- sum(w*(m1-x))
      calculate <- function(freq) {
        glm_fit <- glm.fit(Z,a,weights=freq,family=quasibinomial(),
                           control=glm.control(epsilon=1e-14,maxit=100))
        stopifnot(glm_fit$converged)
        p <- glm_fit$fitted.values
        info <- crossprod(Z,(freq*p*(1-p))*Z)
        arm <- function(k) {
          e <- if (k == 1) p else 1-p
          u <- (a==k)/e
          b <- lm.wfit(X,y,freq*u)$coefficients
          pred <- drop(X%*%b)
          G <- crossprod(X,(freq*u)*X)
          h <- drop(X%*%solve(G,crossprod(X,freq)))
          correction <- h*u*(y-pred)
          logit_weight <- if (k == 1) 1-p else -p
          g <- crossprod(Z,freq*logit_weight*correction)
          logit <- -(a-p)*drop(Z%*%solve(info,g))
          cbind(pred,correction,logit,raw=pred+u*(y-pred))
        }
        rows <- arm(1)-arm(0)
        value <- sum(freq*rows[,"pred"])
        list(value=value,score=rowSums(rows[,1:3])-value,
             raw=rows[,"raw"]-value,logit=rows[,"logit"])
      }
      calc <- calculate(w)
      h <- 1e-6
      num <- vapply(seq_along(w), function(i) {
        v <- (seq_along(w)==i)-w
        (calculate(w+h*v)$value-calculate(w-h*v)$value)/(2*h)
      },numeric(1))
      stopifnot(abs(calc$value-truth)<1e-10, abs(sum(w*calc$score))<1e-10,
                max(abs(calc$score-num))<1e-6)
      rms <- function(z) sqrt(sum(w*z^2))
      c(truth=truth,fit=calc$value,full_sd=rms(calc$score),raw_sd=rms(calc$raw),
        logit_sd=rms(calc$logit),error=max(abs(calc$score-num)))
    }
    print(rbind(propensity=check_population(TRUE),outcome=check_population(FALSE)),
          digits=7)

    ##               truth      fit  full_sd   raw_sd     logit_sd        error
    ## propensity 2.333333 2.333333 2.726188 2.744242 3.142697e-01 6.413772e-10
    ## outcome    1.000000 1.000000 2.281063 2.206752 1.845622e-16 1.529520e-09

In the raw column we used the augmented score with the fitted
probabilities and weighted regressions as if we knew the fits. We
multiplied the estimation error by the square root of the sample size
for all the standard deviations. For the error we took the largest
difference from the numerical derivative over the twelve observations.

## Birth records

Back to the 4,642 births. We kept the seed, order of draws, regressors
and all three fits from ipwra-bootstrap in the book. How much do the
type 7 percentiles differ from the order statistics that would give us
exactly 95% coverage in the limiting rank experiment?

    d <- haven::read_dta("~/projects/books/causal_econometrics_guide/cattaneo2.dta")
    X <- model.matrix(~prenatal1+mmarried+mage+fbaby,d)
    Z <- model.matrix(~mmarried+mage+fbaby+medu,d)
    a <- as.numeric(d$mbsmoke)
    y <- d$bweight
    n <- length(a)
    refit <- function(i) {
      fit <- glm.fit(Z[i,],a[i],family=binomial())
      p <- fit$fitted.values
      stopifnot(fit$converged,all(p>0 & p<1))
      treated <- a[i]==1
      G <- X[i,]
      b1 <- lm.wfit(G[treated,],y[i][treated],1/p[treated])$coefficients
      b0 <- lm.wfit(G[!treated,],y[i][!treated],1/(1-p[!treated]))$coefficients
      sum(colMeans(G)*(b1-b0))
    }
    set.seed(6402)
    rows <- replicate(999,sample.int(n,replace=TRUE),simplify=FALSE)
    draws <- unlist(parallel::mclapply(rows,refit,mc.cores=6))
    stopifnot(is.numeric(draws), length(draws)==999, all(is.finite(draws)))
    s <- sort(draws)
    interval <- quantile(s,c(.025,.975),names=FALSE)
    manual <- c((s[25]+19*s[26])/20,(19*s[974]+s[975])/20)
    stopifnot(max(abs(interval-manual))<1e-10,round(sd(draws),1)==24.2,
              identical(round(interval),c(-283,-188)))
    print(c(estimate=refit(seq_len(n)),se=sd(draws)))

    ##   estimate         se
    ## -233.17915   24.24844

    print(rbind(default=interval,ranks=s[c(25,975)]))

    ##              [,1]      [,2]
    ## default -282.7595 -187.5020
    ## ranks   -282.7613 -187.2717

## Limiting Gaussian experiment

To get the probability in one tail we need the normal distribution
function at a number between the 25th and 26th draws in order. How do we
average it over both? Convert to uniforms first. We get a beta(26,974)
for the 26th. Divide the 25th by the 26th and we get a beta(25,1)
independent of the 26th. We checked the integral putting zero and then
one for the interpolation weight since we know the probabilities exactly
there.

    tail_prob <- function(r,tol) {
      quad <- function(f) integrate(f,0,1,rel.tol=tol,abs.tol=tol/100,
                                    subdivisions=500L)$value
      quad(function(u) dbeta(u,26,974) * vapply(u, function(z)
        quad(function(v) dbeta(v,25,1) *
             pnorm((1-r)*qnorm(z*v)+r*qnorm(z))),numeric(1)))
    }
    tail <- tail_prob(19/20,1e-10)
    stopifnot(abs(tail_prob(0,1e-10)-25/1000)<1e-11,
              abs(tail_prob(1,1e-10)-26/1000)<1e-11,
              abs(tail_prob(19/20,1e-8)-tail)<1e-10)
    print(c(tail=tail,coverage=1-2*tail,rank_coverage=1-2*25/1000),digits=10)

    ##          tail      coverage rank_coverage
    ## 0.02594842193 0.94810315613 0.95000000000

How big a sample would we have to take for this to be a good
approximation? We’ve kept the number of draws fixed and let the study
grow. We don’t know the coverage at the sample size we have for births
or whether we got either model right.