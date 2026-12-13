# The original analysis and the aligned event-time analysis share one fit.
entry_fit <- function(book) {
  wm <- fread(file.path(book, "data/walmart_lw.csv"))
  src <- readLines(file.path(book, "did-continuous.qmd"))
  start <- grep("^\x60\x60\x60\\{r dc-wm-honest,", src)
  stopifnot(length(start) == 1L)
  end <- min(which(seq_along(src) > start & src == "\x60\x60\x60"))
  eval(parse(text = src[(start + 1L):(end - 1L)]))
  times <- c(-6:-2, 0:5)
  stopifnot(identical(et[keep], times), nrow(sg) == length(times))
  list(data = wm, es = es, times = times, b = bh, V = sg,
       original = orig, sensitivity = sens)
}

# Aggregate the named cohort-period coefficients and BOTH covariance indices.
# Unit counts equal cohort sizes because the panel is balanced and unweighted.
event_covariance <- function(fit) {
  d <- fit$data
  es <- fit$es
  b <- coef(es, agg = FALSE)
  V <- vcov(es, attr = TRUE)
  stopifnot(identical(names(b), rownames(V)), identical(rownames(V), colnames(V)),
            all(grepl("^year::-?[0-9]+:cohort::[0-9]+$", names(b))),
            is.null(es$weights), all(d[, .N, by = .(year, fips)]$N == 1L),
            all(d[, .N, by = fips]$N == 23L), uniqueN(d$year) == 23L,
            all(d[, uniqueN(cohort), by = fips]$V1 == 1L))
  event <- as.integer(sub(":cohort::.*$", "", sub("^year::", "", names(b))))
  g <- as.integer(sub("^.*:cohort::", "", names(b)))
  counts <- d[year == min(year), .N, by = cohort]
  n <- counts$N[match(g, counts$cohort)]
  A <- outer(fit$times, event, "==") * rep(n, each = length(fit$times))
  A <- A / rowSums(A)
  dimnames(A) <- list(names(fit$b), names(b))
  aligned <- A %*% V %*% t(A)
  helper <- getFromNamespace("sunab_beta_vcv", "HonestDiD")(es)
  idx <- match(fit$times, helper$cohorts)
  # Independently recompute county contributions using signed, centered changes.
  L <- data.table(g = g, s = g + event)
  direct <- direct_leads(d, L, d$log_retail_emp)
  K <- attr(V, "df.K")
  G <- uniqueN(d$fips)
  scale <- G/(G-1) * (nrow(d)-1)/(nrow(d)-K)
  err <- c(average = max(abs(drop(A %*% b) - fit$b)),
           direct = max(abs(drop(A %*% direct$b) - fit$b)),
           reported_SE = max(abs(sqrt(diag(aligned)) - se(es)[names(fit$b)])),
           helper_beta = max(abs(helper$beta[idx, 1] - fit$b)),
           helper_V = max(abs(helper$sigma[idx, idx] - aligned)),
           direct_V = max(abs(scale * A %*% direct$raw %*% t(A) - aligned)))
  stopifnot(all(err < 1e-9), all(rownames(aligned) == names(fit$b)))
  list(sigma = aligned, error = err, K = K, A = A)
}

# Recover the six signed row pairs and the simulated least-favorable cutoff.
entry_rows <- function(V) {
  B <- diff(diag(12L), differences = 2L)[5:10, -6, drop = FALSE]
  A <- rbind(B, -B)
  stopifnot(all(A == getFromNamespace(".create_A_SD", "HonestDiD")(5, 6, TRUE)))
  S <- A %*% V %*% t(A)
  s <- sqrt(diag(S))[1:6]
  lf <- getFromNamespace(".compute_least_favorable_cv", "HonestDiD")(
    A[, 7:11], S, 0.005, sims = 1000L, seed = 0)
  # The paired noise rows are opposite. Centered LP minima are absolute
  # standardized entry contrasts. Reuse the package's exact random draws.
  set.seed(0)
  draws <- mvtnorm::rmvnorm(1000L, sigma = S)
  direct <- unname(quantile(abs(draws[,1])/s[1], .995))
  stopifnot(abs(lf - direct) < 1e-5)
  list(s = s, lf = lf, direct = direct)
}

entry_grid <- function(b, V, rows, M) {
  grid <- HonestDiD::computeConditionalCS_DeltaSD(b, V, 5, 6, M = M, hybrid_flag = "LF")
  center <- sum(b[5:6])
  s <- rows$s[1]
  bnd <- M / max(rows$s)
  q <- function(L) qnorm(pnorm(L) - (.045/.995) * (pnorm(L) - pnorm(-bnd)))
  sim <- q(rows$lf)
  ideal <- q(qnorm(.9975))
  radius <- M + s * sim
  ok <- abs(center - grid$grid) <= radius
  endpoints <- range(grid$grid[ok])
  step <- diff(range(grid$grid))/(nrow(grid)-1)
  stopifnot(length(ok) == 1000L, all(ok == grid$accept),
            !ok[1], !ok[length(ok)], sum(ok) >= 2L,
            abs(mean(range(grid$grid))) < 1e-8)
  # For |bias| = M and target zero, the nearest grid points straddle zero.
  cov <- function(cut) pnorm(cut) - pnorm(-cut - 2*M/s)
  a <- max(grid$grid[grid$grid <= 0])
  z <- min(grid$grid[grid$grid >= 0])
  grid_cov <- function(cut) pnorm(cut + a/s) - pnorm(-cut - 2*M/s + z/s)
  data.frame(M, center, s, max_s = max(rows$s), lf = rows$lf,
             lower = endpoints[1], upper = endpoints[2],
             sim_low = center-radius, sim_high = center+radius,
             ideal_low = center-M-s*ideal, ideal_high = center+M+s*ideal,
             ideal_cov = cov(ideal), grid_ideal = grid_cov(ideal),
             sim_cov = cov(sim), grid_sim = grid_cov(sim), step,
             checked = sum(ok == grid$accept))
}
