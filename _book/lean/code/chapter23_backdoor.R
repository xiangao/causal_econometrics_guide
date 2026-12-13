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
