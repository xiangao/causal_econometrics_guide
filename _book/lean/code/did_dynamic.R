# Each row is one unit. The first column is event time zero.
propagate <- function(r, x) {
  out <- x
  for (k in seq_len(ncol(x) - 1L))
    out[, k+1L] <- r * out[, k] + x[, k+1L]
  out
}

lead_example <- function(A, B, L) {
  cohort <- rep(c(2, 3, Inf), each = 3)
  date <- rep(1:3, 3)
  event <- date - cohort
  X <- model.matrix(~ factor(cohort) + factor(date) + I(event == -2) +
                      I(event == 0) + I(event == 1))
  y <- c(0, A, L, 0, 0, B, 0, 0, 0)
  b <- unname(lm.fit(X, y)$coefficients)
  w <- solve(crossprod(X), t(X))[6, ]
  expected <- c(1,-5,-2,3,0,4,0,-1) * (A-B)/10
  expected[7:8] <- expected[7:8] + c((A+B)/2, L)
  stopifnot(max(abs(b - expected)) < 1e-12,
            max(abs(w - c(-2,2,0,5,-3,-2,-3,1,2)/5)) < 1e-12)
  c(A = A, B = B, L = L, lead = b[6], impact = b[7], lag = b[8])
}

paired <- function(fit, fb, seed, n = 250L, start = 3L) {
  cf <- function(model, time) {
    tvhte::simulate_counterfactual(fit, model, time, N_star = n,
      Y0_star = numeric(n), X0_star = numeric(n), seed = seed)
  }
  y1 <- cf(fb, start)
  y0 <- cf(fb, Inf)
  fixed <- fb
  fixed$coef[2] <- 0
  f1 <- cf(fixed, start)
  f0 <- cf(fixed, Inf)
  stopifnot(identical(y1$lambda, y0$lambda), identical(y1$lambda, f1$lambda),
            identical(f1$X, f0$X), identical(names(y1), c("Y","X","lambda","t0")))
  total <- y1$Y - y0$Y
  direct <- f1$Y - f0$Y
  fixed$coef[3] <- 0
  vignette <- cf(fixed, start)$Y - cf(fixed, Inf)$Y
  stopifnot(max(abs(direct - vignette)) < 1e-11)
  dx <- (y1$X - y0$X)[,,1]
  theta <- fit$theta
  r <- theta$rho_Y
  beta <- fit$beta[1]
  g <- fb$coef[2]
  h <- fb$coef[3]
  # Reconstruct the innovations without inferring them from simulated outcomes.
  set.seed(seed)
  invisible(rnorm(2*n))
  eps <- matrix(rnorm(n*fit$J, sd = sqrt(theta$sigma_eps2)), n, fit$J)
  delta <- propagate(theta$rho_delta, cbind(y1$lambda[,2], eps))
  D <- matrix(0, n, fit$T)
  D[, start + 0:fit$J] <- delta
  indirect <- beta * propagate(r, dx)
  lagged <- function(z) cbind(0, z[, -ncol(z), drop = FALSE])
  err <- c(direct = max(abs(direct - propagate(r, D))),
           feedback = max(abs(dx - g * lagged(total) - h * lagged(dx))),
           decomposition = max(abs(total - direct - indirect)),
           reduced = max(abs(total - (r+beta*g+h)*lagged(total) +
             r*h*lagged(lagged(total)) - D + h*lagged(D))))
  stopifnot(max(err) < 1e-11)
  list(error = err, means = cbind(increment = colMeans(D), direct = colMeans(direct),
    indirect = colMeans(indirect), total = colMeans(total), dx = colMeans(dx)))
}

# Pass a common training sample and fitted parameters to the Julia simulator.
port_check <- function(sim, fit, fb, project) {
  panel <- tempfile()
  pars <- tempfile()
  on.exit(unlink(c(panel, pars)))
  put <- function(m, path) writeLines(apply(m, 1, function(x)
    paste(sprintf("%.17g", x), collapse = ",")), path)
  put(cbind(sim$Y0, sim$X0, sim$Y, sim$X[,,1]), panel)
  put(matrix(c(fit$T, fit$J, unlist(fit$theta), unlist(fit$prior),
               fit$beta, fb$coef, fb$sigma_eta), nrow = 1), pars)
  lines <- system2("julia", c("--startup-file=no", "--threads=1",
    shQuote(paste0("--project=", project)), "../code/did_dynamic.jl", panel, pars),
    stdout = TRUE, env = c("LD_LIBRARY_PATH=", "OPENBLAS_NUM_THREADS=1","JULIA_NUM_PRECOMPILE_TASKS=2"))
  stopifnot(is.null(attr(lines, "status")), length(lines) == 1L)
  cat(lines, "\n")
}
