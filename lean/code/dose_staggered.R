# Evaluate just the four named chunks in a fresh environment.
book_fits <- function(book) {
  src <- readLines(file.path(book, "did-continuous.qmd"))
  old <- setwd(book)
  on.exit(setwd(old))
  env <- new.env(parent = environment())
  for (tag in c("load", "cells", "agg", "trend")) {
    start <- grep(paste0("^\x60\x60\x60\\{r dc-wm-", tag, ","), src)
    stopifnot(length(start) == 1L)
    end <- min(which(seq_along(src) > start & src == "\x60\x60\x60"))
    eval(parse(text = src[(start + 1L):(end - 1L)]), env)
  }
  env
}

# Independent construction. Each positive row belongs to exactly one cell.
panel_design <- function(d) {
  id <- match(d$fips, unique(d$fips))
  t <- match(d$year, sort(unique(d$year)))
  g <- d$cohort
  w <- d$n_open
  post <- g > 0 & d$year >= g
  stopifnot(!anyNA(d), all(table(id, t) == 1L), all(post == (w > 0)),
            all(w >= 0), all(d[, uniqueN(cohort), by = fips]$V1 == 1L),
            any(g == 0), sum(unique(d$year) < min(g[post])) >= 2L)
  cells <- d[post, .(n = .N, distinct = uniqueN(n_open), dose = mean(n_open),
                      lo = min(n_open),
                      hi = max(n_open)), by = .(cohort, year)][order(year, cohort)]
  cells[, exposure := year - cohort]
  cells[, name := sprintf("w_%d_%d", cohort, year)]
  ix <- match(paste(g, d$year), paste(cells$cohort, cells$year))
  stopifnot(identical(!is.na(ix), post), nrow(cells) == 105L)
  X <- matrix(0, nrow(d), nrow(cells), dimnames = list(NULL, cells$name))
  X[cbind(which(post), ix[post])] <- w[post]
  Z <- outer(g, sort(unique(g[post])), "==") * (d$year - min(d$year[post]) + 1)
  # Tabulate actual county-year rows without using the book's Ng or coefficient order.
  counts <- table(factor(d$year[post] - g[post], levels = 0:13),
                  factor(ix[post], levels = seq_len(ncol(X))))
  counts <- rbind(counts, overall = colSums(counts))
  A <- counts / rowSums(counts)
  stopifnot(all(counts["overall", ] == cells$n), all(rowSums(counts) > 0))
  list(y = d$log_retail_emp, X = X, Z = Z, cells = cells, A = A,
       N = rowSums(counts), id = id, t = t)
}

within_panel <- function(x, id, t) {
  means <- function(g) (rowsum(x, g) / tabulate(g))[g, , drop = FALSE]
  sweep(x - means(id) - means(t), 2L, colMeans(x), "+")
}

# QR gives both the least-squares fit and the weights on the observations.
check_fit <- function(panel, trend, reference, aggregate) {
  with(panel, {
    Xr <- within_panel(X, id, t)
    yr <- within_panel(cbind(y), id, t)
    Zr <- within_panel(Z, id, t)
    extra <- matrix(0, nrow(X), 1L)
    if (trend) {
      Qz <- qr(Zr)
      stopifnot(Qz$rank == ncol(Z))
      Xr <- qr.resid(Qz, Xr)
      yr <- qr.resid(Qz, yr)
    }
    fit <- qr(Xr)
    stopifnot(fit$rank == ncol(X), all(fit$pivot == seq_len(ncol(X))))
    b <- drop(qr.coef(fit, yr))
    u <- drop(qr.resid(fit, yr))
    if (trend) extra <- Zr %*% qr.coef(Qz, within_panel(y - X %*% b, id, t))
    W <- backsolve(qr.R(fit), t(qr.Q(fit)))
    G <- max(id)
    n <- length(y)
    K <- ncol(X) + max(t) + trend * ncol(Z)
    correction <- G / (G - 1) * (n - 1) / (n - K)
    cluster <- rowsum(t(W) * u, id)
    V <- correction * crossprod(cluster)
    m <- drop(A %*% b)
    se <- sqrt(correction * colSums(rowsum(t(A %*% W) * u, id)^2))
    refV <- vcov(reference, attr = TRUE)
    stopifnot(attr(refV, "df.K") == K, attr(refV, "G") == G,
              all(cells$name %in% names(coef(reference))))
    diff <- c(slopes = max(abs(b - coef(reference)[cells$name])),
              covariance = max(abs(V - refV[cells$name, cells$name])),
              estimates = max(abs(m - aggregate[, 1])),
              SE = max(abs(se - aggregate[, 2])),
              variance = max(abs(se^2 - diag(A %*% V %*% t(A)))),
              reproduction = max(abs(W %*% X - diag(ncol(X)))),
              county = max(abs(rowsum(t(W), id))), year = max(abs(rowsum(t(W), t))),
              trend = if (trend) max(abs(W %*% Z)) else 0)
    stopifnot(all(diff < 1e-9))
    list(b = b, W = W, extra = extra, m = m, se = se, errors = diff,
         V = V, K = K, correction = correction)
  })
}

quadratic_check <- function(panel) {
  with(panel, {
    X2 <- within_panel(cbind(X, X^2), id, t)
    Zr <- within_panel(Z, id, t)
    expected <- sum(pmin(2L, cells$distinct))
    ranks <- c(baseline = qr(X2)$rank, trends = qr(qr.resid(qr(Zr), X2))$rank)
    stopifnot(all(ranks == expected), all(cells$lo > 0))
    ranks
  })
}
