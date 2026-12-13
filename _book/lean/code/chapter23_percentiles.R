# Evaluate the book's data and estimator chunks without loading the graph packages.
chapter23_replay <- function(root = "~/projects/books/causal_econometrics_guide") {
  text <- readLines(file.path(root, "graph-to-estimate.qmd"))
  e <- new.env(parent = globalenv())
  for (name in c("backdoor-sim", "frontdoor-sim", "frontdoor-est")) {
    start <- which(text == paste("#| label:", name))
    stopifnot(length(start) == 1L)
    end <- min(which(seq_along(text) > start & text == "```"))
    invisible(capture.output(eval(parse(text = text[(start + 1L):(end - 1L)]), e)))
  }
  e
}

rank_check <- function(x) {
  stopifnot(length(x) == 500L, all(is.finite(x)))
  v <- sort(x)
  endpoints <- c((21*v[13] + 19*v[14])/40, (19*v[487] + 21*v[488])/40)
  stopifnot(max(abs(endpoints - quantile(x, c(.025, .975)))) < 1e-12)
  c(lower = endpoints[1], upper = endpoints[2], rank13 = v[13], rank488 = v[488])
}

# Lower miss probability using adjacent Gaussian order statistics.
gaussian_tail <- function(r, tol = 1e-10) {
  quad <- function(f) integrate(f, 0, 1, abs.tol = tol/100, rel.tol = tol,
                                subdivisions = 500L)$value
  quad(function(u) dbeta(u, 14, 487) * vapply(u, function(z)
    quad(function(v) dbeta(v, 13, 1) *
      pnorm((1-r)*qnorm(z*v) + r*qnorm(z))), numeric(1)))
}

# Columns of the eight empirical moments in the Lean estimator.
cell_estimate <- function(data) {
  k <- 1L + 2L*data$A + data$M
  q <- tabulate(k, 4L) / nrow(data)
  stopifnot(all(q > 0))
  y <- as.vector(rowsum(data$Y, k, reorder = TRUE)) / nrow(data) / q
  p <- q[3] + q[4]
  (q[4]/p - q[2]/(q[1]+q[2])) * ((1-p)*(y[2]-y[1]) + p*(y[4]-y[3]))
}
