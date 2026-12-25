Take the covariates from both regressions in a given example in Chapter
4 or 6. How often do we see exactly the same combination in both arms?
We count such profiles and check the equations in the proofs. We can
only see who is in our sample. In the proofs we assume positive
probability for both arms at every profile.

    baseline <- c("sex", "race", "age", "school", "smokeintensity",
                  "smokeyrs", "exercise", "active", "wt71")
    nhefs <- as.data.frame(lapply(causaldata::nhefs_complete[
      c("qsmk", "wt82_71", baseline)], as.numeric))
    birth <- haven::read_dta("~/projects/books/causal_econometrics_guide/cattaneo2.dta")
    outcome <- c("prenatal1", "mmarried", "mage", "fbaby")
    smoking <- c("mmarried", "mage", "fbaby", "medu")
    support <- function(d, treatment, covariates) {
      a <- d[[treatment]]
      x <- d[covariates]
      stopifnot(all(a %in% 0:1), !anyNA(x))
      sizes <- vapply(0:1, function(k) nrow(unique(x[a == k, ])), integer(1))
      profiles <- nrow(unique(x))
      c(n = nrow(x), profiles = profiles, both_arms = sum(sizes) - profiles)
    }
    rbind(NHEFS = support(nhefs, "qsmk", baseline),
          birthweight = support(birth, "mbsmoke", union(outcome, smoking)))

    ##                n profiles both_arms
    ## NHEFS       1566     1566         0
    ## birthweight 4642      916       284

For each block of equations we report the largest absolute column sum
divided by sample size. The units depend on the column and the outcome.
We use the raw probabilities in the logistic score and apply Chapter 4’s
clipping rule only when computing the AIPW contrast. We refit the logit
with a tighter convergence tolerance to measure how much the estimate
and its standard error change. We also compare each block to the
sufficient tolerance 1/sqrt(n) in `CheckedRule.coverage`. We use the
chapter’s original units throughout. Rescaling a feature would rescale
its score.

    check <- function(d, treatment, response, w, z, clip, critical) {
      a <- as.numeric(d[[treatment]])
      y <- as.numeric(d[[response]])
      n <- length(a)
      joint <- reformulate(paste0(treatment, " * (", paste(w, collapse=" + "), ")"),
                           response)
      mu <- lm(joint, data=d)
      arm <- function(k) {
        nd <- d
        nd[[treatment]] <- k
        predict(mu, newdata=nd)
      }
      m1 <- arm(1)
      m0 <- arm(0)
      W <- model.matrix(reformulate(w), d)
      size <- function(M, r) max(abs(crossprod(M, r))) / n
      residual <- m0 + a * (m1 - m0) - y
      main <- size(W, residual)
      interaction <- size(W, a * residual)
      stopifnot(isTRUE(all.equal(max(main, interaction),
                                size(model.matrix(mu), residual), tolerance=1e-12)))
      print(c(main=main, interaction=interaction, control=size(W, (1-a)*(m0-y))))
      fit <- function(control) {
        pi_fit <- glm(reformulate(z, treatment), data=d, family=binomial(),
                      control=control)
        stopifnot(pi_fit$converged, nobs(pi_fit) == n, nobs(mu) == n)
        raw <- predict(pi_fit, newdata=d, type="response")
        p <- pmin(pmax(raw, clip), 1-clip)
        stopifnot(all(p > 0 & p < 1))
        tau <- (a*(y-m1)/p + m1) - ((1-a)*(y-m0)/(1-p) + m0)
        se <- sd(tau) / sqrt(n)
        c(logit=size(model.matrix(pi_fit), raw-a), min_p=min(raw), max_p=max(raw),
          estimate=mean(tau), se=se, lo=mean(tau)-critical*se, hi=mean(tau)+critical*se)
      }
      result <- rbind(default=fit(glm.control()),
                      tight=fit(glm.control(epsilon=1e-14, maxit=100)))
      largest <- max(main, interaction, result["default", "logit"])
      stopifnot(largest <= 1/sqrt(n))
      print(c(largest=largest, tolerance=1/sqrt(n), scaled=n^0.25 * largest))
      print(result, digits=7)
      print(result["tight", c("estimate", "se")] - result["default", c("estimate", "se")])
      invisible(result["default", ])
    }

We measure weight change in kilograms and birthweight in grams.

    quit <- check(nhefs, "qsmk", "wt82_71", baseline, baseline, .01, qnorm(.975))

    ##         main  interaction      control
    ## 3.324941e-13 1.014470e-12 1.338488e-12
    ##      largest    tolerance       scaled
    ## 1.014470e-12 2.526993e-02 6.381711e-12
    ##                logit      min_p     max_p estimate        se       lo       hi
    ## default 9.271267e-13 0.04687428 0.7492978 3.292701 0.4980652 2.316512 4.268891
    ## tight   3.755985e-14 0.04687428 0.7492978 3.292701 0.4980652 2.316512 4.268891
    ##      estimate            se
    ## -2.886580e-14  3.691492e-14

    bw <- check(birth, "mbsmoke", "bweight", outcome, smoking, 0, 1.96)

    ##         main  interaction      control
    ## 1.800400e-10 1.051111e-10 7.452135e-11
    ##      largest    tolerance       scaled
    ## 1.241748e-08 1.467734e-02 1.024966e-07
    ##                logit      min_p     max_p  estimate       se        lo
    ## default 1.241748e-08 0.05685851 0.7236053 -233.7737 23.30184 -279.4454
    ## tight   2.317912e-14 0.05685851 0.7236053 -233.7737 23.30184 -279.4454
    ##                hi
    ## default -188.1021
    ## tight   -188.1021
    ##     estimate           se
    ## 7.831099e-08 1.095988e-07

    stopifnot(round(quit["estimate"], 3) == 3.293, round(quit["se"], 4) == .4981,
              round(bw["estimate"], 3) == -233.774, round(bw["se"]) == 23)

Even if we get both fits right numerically here, how would we know we
specified the models correctly or how well the solver will do on larger
samples?

## A separated sample

Suppose we give the 50 controls a value of −1 for the regressor and the
50 treated a +1. That gives us 100 observations. We put in zero for
everybody’s outcome so we can solve the outcome equations with zero
coefficients. Set the logit intercept to zero. By symmetry the intercept
score vanishes. For any finite slope we still get a strictly negative
mean score for the slope. We keep increasing the slope until both mean
scores are below 0.1 in absolute value.

    x <- rep(c(-1, 1), each=50)
    a <- as.numeric(x > 0)
    Z <- cbind(intercept=1, slope=x)
    scores <- t(vapply(0:4, function(b) {
      as.numeric(crossprod(Z, plogis(b*x)-a)) / length(x)
    }, numeric(2)))
    colnames(scores) <- colnames(Z)
    largest <- apply(abs(scores), 1, max)
    pass <- largest <= 1/sqrt(length(x))
    print(data.frame(coefficient=0:4, scores, pass))

    ##   coefficient     intercept       slope  pass
    ## 1           0  0.000000e+00 -0.50000000 FALSE
    ## 2           1  8.881784e-18 -0.26894142 FALSE
    ## 3           2 -1.054712e-16 -0.11920292 FALSE
    ## 4           3  2.886580e-17 -0.04742587  TRUE
    ## 5           4  1.110223e-18 -0.01798621  TRUE

    stopifnot(all(scores[, "slope"] < 0), identical(which(pass)[1], 4L))

We only had to go up to 3. So we can get close enough even with
separation in this sample. Of course if we always assigned treatment
this way we wouldn’t have overlap in the population.