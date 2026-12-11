We differentiate the Chapter 6 estimator as one birth record receives
additional weight. This changes the smoking regression, both weighted
birthweight regressions, and the population over which we average
predictions. We check the resulting influence values by perturbing
individual record weights and refitting all three regressions.

    d <- haven::read_dta("~/projects/books/causal_econometrics_guide/cattaneo2.dta")
    X <- model.matrix(~prenatal1+mmarried+mage+fbaby,d)
    Z <- model.matrix(~mmarried+mage+fbaby+medu,d)
    a <- as.numeric(d$mbsmoke)
    y <- d$bweight
    n <- length(a)
    estimate <- function(freq, influence=FALSE) {
      ps <- glm.fit(Z,a,weights=freq,family=quasibinomial())
      stopifnot(ps$converged)
      p <- ps$fitted.values
      arm <- function(treated) {
        e <- if(treated) p else 1-p
        w <- (a==treated)/e
        b <- lm.wfit(X,y,freq*w)$coefficients
        pred <- drop(X%*%b)
        if(!influence) return(pred)
        target <- drop(X%*%solve(crossprod(X,w*X)/n,colMeans(X)))
        residual_score <- target*w*(y-pred)
        slope <- if(treated) -(1-p) else p
        gradient <- colMeans((slope*residual_score)*Z)
        ps_term <- (a-p)*drop(Z%*%solve(crossprod(Z,p*(1-p)*Z)/n,gradient))
        pred + residual_score + ps_term
      }
      contrast <- arm(TRUE)-arm(FALSE)
      if(influence) return(contrast-mean(contrast))
      weighted.mean(contrast,freq)
    }
    unit <- rep(1,n)
    value <- estimate(unit)
    influence <- estimate(unit,TRUE)
    indices <- unique(c(which.max(abs(influence)),round(seq(1,n,length.out=20))))
    errors <- vapply(indices,function(j) {
      h <- numeric(n)
      h[j] <- .001
      n*(estimate(unit+h)-estimate(unit-h))/.002-influence[j]
    },numeric(1))
    stopifnot(max(abs(errors))<.001)
    print(c(estimate=value, analytic_se=sd(influence)/sqrt(n),
            largest_derivative_error=max(abs(errors))))

    ##                 estimate              analytic_se largest_derivative_error
    ##            -2.331792e+02             2.488959e+01             4.554974e-05

To compare IPWRA with AIPW on the same records, we hold the propensity
weights fixed. In each arm we multiply the change from unweighted to
weighted outcome coefficients by the difference between the full-sample
feature means and their inverse-weighted arm totals divided by the full
sample size. The weighted regression has an intercept, so its weighted
residual sum vanishes. Subtracting the two arm contributions therefore
gives IPWRA minus AIPW.

    p <- glm.fit(Z,a,family=binomial())$fitted.values
    arm_difference <- function(in_arm,e) {
      w <- in_arm/e
      old <- lm.fit(X[in_arm,],y[in_arm])$coefficients
      new <- lm.wfit(X[in_arm,],y[in_arm],w[in_arm])$coefficients
      old_pred <- drop(X%*%old)
      augmented <- mean(old_pred+w*(y-old_pred))
      shift <- colMeans((1-w)*X)*(new-old)
      stopifnot(abs(sum(shift)-(mean(X%*%new)-augmented))<1e-8)
      list(augmented=augmented, shift=shift)
    }
    treated <- arm_difference(a==1,p)
    control <- arm_difference(a==0,1-p)
    aipw <- treated$augmented-control$augmented
    terms <- treated$shift-control$shift
    stopifnot(abs(sum(terms)-(value-aipw))<1e-8)
    print(rbind(smoking=treated$shift, nonsmoking=control$shift, contrast=terms))

    ##            (Intercept)   prenatal1   mmarried        mage        fbaby
    ## smoking    -0.79932285  0.08364846 0.10364982  1.18059435 0.0306558552
    ## nonsmoking  0.05190172 -0.01414287 0.00166085 -0.03509206 0.0003074522
    ## contrast   -0.85122456  0.09779133 0.10198897  1.21568641 0.0303484030

    print(c(aipw=aipw,ipwra=value,difference=sum(terms)))

    ##         aipw        ipwra   difference
    ## -233.7737428 -233.1791523    0.5945906
