Here is one way to know the effect in the population and check the
interval in Chapter 4. Pick one of the 1,566 complete cases at random
with equal probabilities for each person we want to generate. Use that
profile to draw quitting status from the fitted logit. For weight change
take the fitted mean for that arm and add independent normal noise with
the residual standard deviation from the outcome regression. We know the
effect since we can average both fitted potential outcomes over all the
profiles and subtract. We keep these calibration estimates fixed.

    variables <- c("sex", "race", "age", "school", "smokeintensity", "smokeyrs",
                   "exercise", "active", "wt71")
    data <- as.data.frame(lapply(causaldata::nhefs_complete[c("qsmk", "wt82_71", variables)],
                                 as.numeric))
    X <- model.matrix(reformulate(variables), data)
    n <- nrow(X)
    calibration <- lm.fit(cbind(X, X * data$qsmk), data$wt82_71)
    arm_means <- function(X, fit) {
      p <- ncol(X)
      control <- drop(X %*% fit$coefficients[seq_len(p)])
      gain <- drop(X %*% fit$coefficients[p + seq_len(p)])
      list(control = control, treated = control + gain, gain = gain)
    }
    population <- arm_means(X, calibration)
    sigma <- sqrt(sum(calibration$residuals^2) / calibration$df.residual)
    propensity <- glm.fit(X, data$qsmk, family = binomial())$fitted.values
    truth <- mean(population$gain)
    stopifnot(min(propensity) > 0.01, max(propensity) < 0.99)

We drew as many people each time as we had in the chapter. Since we know
both models we can calculate an oracle interval on exactly the same
sample as the fitted interval. Both use the sample standard deviation of
the augmented scores divided by the square root of sample size. The
fitted interval uses the chapter’s clipping rule. On each of the same
datasets we also replace the fitted propensity with the observed
quitting share, replace the outcome regression with the two observed arm
means, or make both replacements. These reduced fits omit all baseline
covariates. The data-generating process and the population target stay
the same.

    one_sample <- function(i) {
      set.seed(4021000 + i)
      rows <- sample.int(n, n, replace = TRUE)
      design <- X[rows, , drop = FALSE]
      p <- propensity[rows]
      a <- rbinom(n, 1, p)
      noise <- rnorm(n, sd = sigma)
      y <- population$control[rows] + a * population$gain[rows] + noise
      mu_fit <- lm.fit(cbind(design, design * a), y)
      pi_fit <- glm.fit(design, a, family = binomial())
      stopifnot(mu_fit$rank == 2 * ncol(design), pi_fit$converged)
      mu <- arm_means(design, mu_fit)
      raw <- pi_fit$fitted.values
      q <- pmin(0.99, pmax(0.01, raw))
      score <- function(m1, m0, prob) {
        m1 - m0 + a * (y-m1) / prob - (1-a) * (y-m0) / (1-prob)
      }
      fitted <- score(mu$treated, mu$control, q)
      share <- mean(a)
      arm1 <- mean(y[a == 1])
      arm0 <- mean(y[a == 0])
      wrong_propensity <- score(mu$treated, mu$control, share)
      residual_weight <- function(arm) {
        gram <- crossprod(design, arm * design) / n
        drop(design %*% solve(gram, colMeans(design)))
      }
      regression_score <- mu$gain + a * residual_weight(a) * (y-mu$treated) -
        (1-a) * residual_weight(1-a) * (y-mu$control)
      stopifnot(abs(mean(regression_score)-mean(wrong_propensity)) < 1e-9)
      wrong_outcome <- score(arm1, arm0, q)
      # Differentiate the clipped AIPW score, then use the fitted logistic
      # information and the two sample-mean equations for the nuisance fits.
      stopifnot(!any(raw == 0.01 | raw == 0.99))
      slope <- -raw*(1-raw)*(raw > 0.01 & raw < 0.99) *
        (a*(y-arm1)/q^2 + (1-a)*(y-arm0)/(1-q)^2)
      information <- crossprod(design, raw*(1-raw)*design)/n
      logistic_adjustment <- (a-raw)*drop(design %*%
        solve(information, colMeans(slope*design)))
      mean_adjustment <- mean(1-a/q)*a*(y-arm1)/share +
        mean((1-a)/(1-q)-1)*(1-a)*(y-arm0)/(1-share)
      adjusted_score <- wrong_outcome + logistic_adjustment + mean_adjustment
      stopifnot(abs(mean(adjusted_score)-mean(wrong_outcome)) < 1e-7)
      both_wrong <- score(arm1, arm0, share)
      stopifnot(abs(mean(both_wrong) - (arm1-arm0)) < 1e-10)
      oracle <- population$gain[rows] + a * noise / p - (1-a) * noise / (1-p)
      check <- function(score) {
        se <- sd(score) / sqrt(n)
        c(estimate = mean(score), se = se, covered = abs(mean(score)-truth) <= qnorm(0.975)*se)
      }
      c(check(fitted), check(oracle), check(wrong_propensity), check(wrong_outcome),
        check(both_wrong), clipped = sum(q != raw), check(regression_score), check(adjusted_score))
    }
    draws <- parallel::mclapply(seq_len(1000), one_sample, mc.cores = 4)
    stopifnot(all(vapply(draws, function(z) is.numeric(z) && length(z) == 22L && all(is.finite(z)), logical(1))))
    results <- do.call(rbind, draws)
    summary_row <- function(z) {
      rate <- mean(z[,3])
      c(mean_estimate = mean(z[,1]), sampling_sd = sd(z[,1]), mean_se = mean(z[,2]),
        coverage = rate, mcse = sqrt(rate*(1-rate)/nrow(z)))
    }
    oracle_sd <- sqrt(mean((population$gain - truth)^2 + sigma^2/(propensity*(1-propensity))) / n)
    print(c(target_kg = truth, residual_sd = sigma, oracle_sampling_sd = oracle_sd,
            clipped_scores = sum(results[,16])))

    ##          target_kg        residual_sd oracle_sampling_sd     clipped_scores 
    ##          3.3860517          7.4235686          0.4610956          0.0000000

    print(rbind(fitted = summary_row(results[,1:3]), oracle = summary_row(results[,4:6]),
                wrong_propensity = summary_row(results[,7:9]), wrong_outcome = summary_row(results[,10:12]),
                both_wrong = summary_row(results[,13:15]),
                regression_adjusted = summary_row(results[,17:19]),
                propensity_adjusted = summary_row(results[,20:22])))

    ##                     mean_estimate sampling_sd   mean_se coverage        mcse
    ## fitted                   3.384328   0.4733430 0.4618228    0.945 0.007209369
    ## oracle                   3.380647   0.4687323 0.4619915    0.949 0.006956939
    ## wrong_propensity         3.386248   0.4673977 0.4280612    0.937 0.007683163
    ## wrong_outcome            3.381166   0.4762643 0.4971769    0.957 0.006414905
    ## both_wrong               2.547750   0.4754195 0.4568485    0.532 0.015778973
    ## regression_adjusted      3.386248   0.4673977 0.4571000    0.951 0.006826346
    ## propensity_adjusted      3.381166   0.4762643 0.4649091    0.944 0.007270763

    paired <- results[,19] - results[,9]
    print(c(gained = sum(paired == 1), lost = sum(paired == -1),
            coverage_change = mean(paired), paired_mcse = sd(paired)/sqrt(length(paired))))

    ##          gained            lost coverage_change     paired_mcse
    ##    14.000000000     0.000000000     0.014000000     0.003717233

    crude <- weighted.mean(population$treated, propensity) -
      weighted.mean(population$control, 1-propensity)
    print(c(population_crude = crude, crude_bias = crude-truth))

    ## population_crude       crude_bias 
    ##        2.5405815       -0.8454703

If we put in a constant for the propensity we just get the average
difference from the two fitted regressions. In this simulation we made
the outcome model linear. Then in each arm the first order weight on the
residual satisfies the population least squares normal equations. We
compare the standard deviation we get this way with the standard error
we would get from the scores alone. We also check the weighted squared
error identity in both arms.

    regression_weight <- function(p) {
      gram <- crossprod(X, p * X) / n
      w <- drop(X %*% solve(gram, colMeans(X)))
      stopifnot(max(abs(colMeans((1-p*w)*X))) < 1e-9,
                abs(mean(1/p - p*w^2) - mean(p*(1/p-w)^2)) < 1e-9)
      w
    }
    w1 <- regression_weight(propensity)
    w0 <- regression_weight(1-propensity)
    gain_var <- mean((population$gain-truth)^2)
    arm_var <- function(w1,w0) mean(propensity*w1^2 + (1-propensity)*w0^2)
    share <- mean(propensity)
    print(c(regression_sd = sqrt((gain_var + sigma^2*arm_var(w1,w0))/n),
            score_only_sd = sqrt((gain_var + sigma^2*arm_var(1/share,1/(1-share)))/n)))

    ## regression_sd score_only_sd
    ##     0.4569294     0.4302238
