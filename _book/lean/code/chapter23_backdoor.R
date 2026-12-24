# Column order agrees with BackdoorScore.lean.
check_backdoor_fit <- function(data) {
  x <- data$X
  a <- data$A
  y <- data$Y
  z <- cbind(1, x)
  v <- cbind(1, a, x)
  fit <- glm.fit(z, a, family = binomial())
  ols <- lm.fit(v, y)
  d <- c(unname(fit$coefficients) - c(0,1), unname(ols$coefficients) - c(0,2,1))
  delta <- max(abs(d))
  stopifnot(fit$converged, fit$rank == 2, ols$rank == 3, delta <= 1)
  s <- 2*a - 1
  e <- y - 2*a - x
  q <- -s*x
  w <- s * (1 + exp(q))
  g <- cbind(-exp(q)*e, -exp(q)*e*x, -w, 1-w*a, -w*x)
  h <- exp(q+2+abs(x)) * (2+abs(x))^2 * (1+abs(e))
  original <- 2 + w*e
  fitted <- 2 + d[4] + s*(1+exp(q-s*drop(z %*% d[1:2]))) *
    (e-drop(v %*% d[3:5]))
  linear <- drop(g %*% d)
  remainder <- fitted-original-linear
  stopifnot(all(abs(remainder) <= delta^2*h + 1e-12))
  score <- c(colMeans(z*(plogis(drop(z %*% fit$coefficients))-a)),
             colMeans(v*(drop(v %*% ols$coefficients)-y)))
  margin <- plogis(-1-2*abs(x))
  low <- function(X) min(eigen(crossprod(X)/nrow(X), symmetric = TRUE,
                               only.values = TRUE)$values)
  info <- min(low(z * margin), low(v))
  baseline <- c(colMeans(z*(plogis(x)-a)), colMeans(v*(-e)))
  stopifnot(info > 0, info*delta <= (1+delta)*sum(abs(score)+abs(baseline)))
  c(estimate = mean(fitted), oracle = mean(original), linear = mean(linear),
    remainder = mean(remainder), bound = delta^2*mean(h),
    coefficient_error = delta, equation_error = max(abs(score)),
    information = info, tolerance = sum(abs(score)), oracle_se = sd(original)/sqrt(nrow(data)))
}

check_backdoor_resamples <- function(book) {
  data <- book$data_bd
  study <- check_backdoor_fit(data)
  set.seed(99)
  draws <- replicate(500, check_backdoor_fit(
    data[sample.int(nrow(data), replace = TRUE), ]))
  difference <- max(abs(c(study["estimate"],draws["estimate",]) -
                          c(book$aipw,book$boot_bd)))
  stopifnot(difference < 1e-11)
  list(study = study, draws = draws, difference = difference)
}

# Population IRLS under the chapter's logistic assignment law. Symmetry
# fixes the intercept at zero. Work per observation throughout.
population_logit <- function(cutoff = 12, control = glm.control()) {
  expectation <- function(f) {
    integrate(function(x) dnorm(x) * f(x), -cutoff, cutoff,
              abs.tol = 1e-14, rel.tol = 1e-12, subdivisions = 500L)$value
  }
  score <- function(b) expectation(function(x) x * (plogis(b*x) - plogis(x)))
  curvature <- function(b) expectation(function(x) x^2 * dlogis(b*x))
  deviance <- function(b) 2 * expectation(function(x)
    log1p(exp(b*x)) - b*x*plogis(x))
  # Initial mean (A + 0.5)/2. The first working weights are constant.
  b <- (log(3) + 4/3) * expectation(function(x) x * (2*plogis(x) - 1))
  old <- -2 * log(0.75)
  path <- vector("list", control$maxit)
  for (k in seq_len(control$maxit)) {
    current <- deviance(b)
    change <- abs(current - old) / current
    gradient <- score(b)
    path[[k]] <- data.frame(step = k, slope = b, change = change, score = gradient)
    if (change < control$epsilon) return(do.call(rbind, path[seq_len(k)]))
    b <- b - gradient / curvature(b)
    old <- current
  }
  stop("Population iteration hit maxit")
}

# Independent check using glm.fit on a grid with both possible responses.
# We specify mustart because changing the prior weights alone would also
# change the binomial family's initial means.
grid_logit <- function(step = 0.005) {
  x <- rep(seq(-10, 10, by = step), 2L)
  y <- rep(0:1, each = length(x)/2)
  weights <- dnorm(x) * plogis((2*y-1)*x) * step * 1e7
  fit <- withCallingHandlers(
    glm.fit(cbind(1, x), y, weights = weights, family = binomial(),
            mustart = (y + 0.5)/2),
    warning = function(w) {
      if (grepl("non-integer #successes", conditionMessage(w), fixed = TRUE))
        invokeRestart("muffleWarning")
    })
  stopifnot(fit$converged, abs(fit$coefficients[1]) < 1e-12)
  data.frame(step = fit$iter, slope = unname(fit$coefficients[2]),
             score = weighted.mean(x*(fit$fitted.values - y), weights))
}
