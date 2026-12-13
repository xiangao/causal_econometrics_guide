# Source dose_staggered.R first. Use the same observations and cell names.
lead_reference <- function(book) {
  env <- book_fits(book)
  src <- readLines(file.path(book, "did-continuous.qmd"))
  start <- grep("^\x60\x60\x60\\{r dc-wm-pre,", src)
  stopifnot(length(start) == 1L)
  end <- min(which(seq_along(src) > start & startsWith(src, "ggplot(")))
  eval(parse(text = src[(start + 1L):(end - 1L)]), env)
  env
}

lead_design <- function(ref) {
  d <- copy(ref$wm)
  L <- copy(ref$leads)
  L[, name := ref$lcols]
  L[, distance := g - s]
  L[, n := ref$Ng[J(g)]$N]
  for (j in seq_len(nrow(L)))
    set(d, j = L$name[j], value = as.integer(d$cohort == L$g[j] & d$year == L$s[j]))
  for (nm in ref$wcols)
    set(d, j = sub("^w_", "bin_", nm), value = as.integer(d[[nm]] > 0))
  # Adding the indicator leaves one redundant count column in each constant cell.
  variable <- vapply(ref$wcols, function(nm) uniqueN(d[[nm]][d[[nm]] > 0]) > 1L, TRUE)
  stopifnot(sum(variable) == 102L, nrow(L) == 203L,
            all(d[, .N, by = .(fips, year)]$N == 1L), uniqueN(d$fips) == 1288L,
            nrow(d) == 1288L * 23L, all(d[, uniqueN(cohort), by = fips]$V1 == 1L),
            all((d$n_open > 0) == (d$cohort > 0 & d$year >= d$cohort)))
  setnames(d, ref$wcols[variable], sub("^w_", "wv_", ref$wcols[variable]))
  A <- t(vapply(2:22, function(e) {
    w <- L$n * (L$distance == e)
    w / sum(w)
  }, numeric(nrow(L))))
  rownames(A) <- -seq(2L, 22L)
  list(d = d, L = L, A = A)
}

# Unit-by-lead contributions. In a balanced panel a centered change removes
# the unit intercept, with the cohort and never-treated means centered separately.
direct_leads <- function(d, L, y) {
  id <- match(d$fips, unique(d$fips))
  ng <- max(id)
  score <- matrix(0, ng, nrow(L))
  beta <- numeric(nrow(L))
  for (j in seq_len(nrow(L))) {
    a <- which(d$year == L$s[j])
    b <- which(d$year == L$g[j] - 1L)
    b <- b[match(id[a], id[b])]
    change <- y[a] - y[b]
    cohort <- d$cohort[a] == L$g[j]
    never <- d$cohort[a] == 0L
    m <- mean(change[cohort])
    m0 <- mean(change[never])
    beta[j] <- m - m0
    score[id[a[cohort]], j] <- (change[cohort] - m) / sum(cohort)
    score[id[a[never]], j] <- -(change[never] - m0) / sum(never)
  }
  list(b = beta, raw = crossprod(score))
}

lead_fits <- function(ref, study) {
  d <- study$d
  L <- study$L
  A <- study$A
  forms <- list(
    binary = log_retail_emp ~ ..("^l_") + ..("^bin_") | fips + year,
    dose = log_retail_emp ~ ..("^l_") + ..("^w[v]?_") | fips + year,
    augmented = log_retail_emp ~ ..("^l_") + ..("^bin_") + ..("^wv_") | fips + year)
  full <- parallel::mclapply(forms, function(f)
    feols(f, d, cluster = ~fips, nthreads = 1L, fixef.tol = 1e-9), mc.cores = 3L)
  tight <- feols(log_retail_emp ~ ..("^l_") | fips + year, ref$un,
                 cluster = ~fips, fixef.tol = 1e-9, nthreads = 1L)
  fits <- c(list(untreated = ref$fit_pre, tight = tight), full)
  stopifnot(all(lengths(lapply(fits, coef)) == c(203, 203, 308, 308, 410)))
  lapply(fits, function(f) {
    b <- coef(f)[L$name]
    V <- vcov(f, attr = TRUE)
    K <- attr(V, "df.K")
    G <- attr(V, "G")
    V <- V[L$name, L$name]
    raw <- vcov(f, ssc = ssc(K.adj = FALSE, G.adj = FALSE))[L$name, L$name]
    factor <- G / (G - 1) * (nobs(f) - 1) / (nobs(f) - K)
    stopifnot(max(abs(V - raw * factor)) < 1e-10)
    list(b = b, raw = raw, V = V, K = K, n = nobs(f), factor = factor,
         estimate = drop(A %*% b), se = sqrt(diag(A %*% V %*% t(A))),
         residual = resid(f))
  })
}

# Use the contrast for the 1990 cohort in 1988 relative to 1989.
# The outcome is zero until adoption, including every never-treated row.
post_only <- function(study) {
  d <- copy(study$d)
  g <- 1990L
  s <- 1988L
  j <- match(sprintf("l_%d_%d", g, s), study$L$name)
  n <- study$L$n[j]
  n0 <- uniqueN(d[cohort == 0, fips])
  w <- function(k, t)
    ((k == g) / n - (k == 0L) / n0) * ((t == s) - (t == g - 1L))
  d[, z := w(cohort, cohort - 1L) - w(0L, cohort - 1L) + w(0L, year)]
  d[n_open == 0L, z := 0]
  stopifnot(all(d[n_open == 0L, z] == 0))
  # Rescale the target post cell to -1.
  d[, z := z / (1 / n + 1 / n0)]
  fit <- feols(z ~ ..("^l_") + ..("^w[v]?_") | fips + year, d, nthreads = 1L)
  c(untreated = direct_leads(d, study$L, d$z)$b[j],
    full = unname(coef(fit)[study$L$name[j]]))
}
