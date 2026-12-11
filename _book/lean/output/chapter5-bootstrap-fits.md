We replay the chapter’s 1,000 participant resamples. Within each
resample we refit the propensity regression. Copies of one participant
have the same outcome, covariates and fitted propensity. We multiply
their quantile-loss weight by their multiplicity. For each arm, outcome
sign and sensitivity level we check whether the fitted residuals and
dual scores satisfy the sufficient condition in the Lean proof.

    d <- causaldata::nhefs_complete
    fit <- glm(qsmk ~ sex + age + race + education + smokeintensity +
                 smokeyrs + exercise + active + wt71, data = d, family = binomial())
    X <- model.matrix(fit)
    check_fit <- function(G, y, w, tau) {
      b <- suppressWarnings(quantreg::rq.wfit(G, y, tau = tau, weights = w,
                                              method = "br"))$coefficients
      r <- drop(y - G %*% b)
      active <- abs(r) < 1e-8
      if (sum(active) != ncol(G) || qr(G[active,,drop=FALSE])$rank != ncol(G))
        return(NA_real_)
      score <- w * (tau - (r < 0))
      score[active] <- solve(t(G[active,]), -crossprod(G[!active,], score[!active]))
      stopifnot(max(abs(crossprod(G, score))) < 1e-7)
      normalized <- score[active] / w[active]
      min(normalized - (tau-1), tau - normalized)
    }
    check_sample <- function(b) {
      rows <- sample.int(nrow(X), replace = TRUE)
      count <- tabulate(rows, nbins = nrow(X))
      model <- glm.fit(X[rows,], d$qsmk[rows], family = binomial())
      stopifnot(model$converged)
      p <- plogis(drop(X %*% model$coefficients))
      unlist(lapply(0:1, function(a) {
        ix <- which(d$qsmk == a & count > 0)
        e <- if (a == 1) p[ix] else 1-p[ix]
        w <- count[ix]*(1-e)/e
        unlist(lapply(c(-1, 1), function(sign) {
          vapply(seq(1, 2, 0.1), function(L) {
            check_fit(X[ix,], sign*d$wt82_71[ix], w, L/(1+L))
          }, numeric(1))
        }))
      }))
    }
    RNGkind("L'Ecuyer-CMRG")
    set.seed(2026)
    results <- parallel::mclapply(seq_len(1000), check_sample, mc.cores = 6)
    stopifnot(all(vapply(results, function(x) is.numeric(x) && length(x)==44, logical(1))))
    margin <- unlist(results)
    print(c(fits = length(margin), strict = sum(margin > 1e-8, na.rm = TRUE),
            other_active_sets = sum(is.na(margin)), smallest_checked = min(margin, na.rm=TRUE)))

    ##              fits            strict other_active_sets  smallest_checked
    ##       4.40000e+04       4.40000e+04       0.00000e+00       7.71734e-07
