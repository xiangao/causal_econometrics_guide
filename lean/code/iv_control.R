# Chapter 14, Equations 3 and 4. The named chunks contain the Gaussian example.
iv_book <- function(book = "~/projects/books/causal_econometrics_guide") {
    lines <- readLines(file.path(book, "iv-rdd.qmd"), warn = FALSE)
    e <- new.env(parent = globalenv())
    for (label in c("iv1", "iv2", "iv_cf")) {
        start <- which(startsWith(lines, paste0("```{r ", label, ",")))
        stopifnot(length(start) == 1L)
        end <- min(which(seq_along(lines) > start & lines == "```"))
        eval(parse(text = lines[(start+1L):(end-1L)]), envir = e)
    }
    e
}

# Intercept removed by centering. d is the vector of weights on the outcome
# for the residual coefficient. HC0 uses the augmented residual under the null.
iv_fit <- function(z, w, y) {
    n <- length(w)
    z <- z-mean(z)
    w <- w-mean(w)
    y <- y-mean(y)
    h <- z * (sum(z*w)/sum(z^2))
    v <- w-h
    H <- sum(h^2)
    V <- sum(v^2)
    beta <- sum(z*y)/sum(z*w)
    d <- v/V - h/H
    rho <- sum(d*y)
    e <- y-beta*w-rho*v
    s <- sqrt(sum(e^2)/(n-3))
    c(beta = beta, rho = rho, se_iv = sqrt(sum((y-beta*w)^2)/((n-2)*H)),
      se_cf = s/sqrt(H), se_rho = s*sqrt(1/H+1/V),
      hc0 = sqrt(sum((d*e)^2)), sse_gap = sum((y-beta*w)^2)-sum(e^2),
      rho_part = V*rho^2)
}

iv_compare <- function(book) {
    d <- book$data
    check <- iv_fit(d$z, d$w, d$y)
    get <- function(fit, name) unname(summary(fit)$coefficients[name, 1:2])
    a <- rbind(OLS = get(book$lm,"w"), adjusted = get(book$lm.full,"w"),
               TSLS = get(book$tsls.model,"w"), manual = get(book$tsls_manual,"w_hat"),
               augmented = get(book$lm_cf,"w"), residual = get(book$lm_cf,"v_hat"))
    colnames(a) <- c("Estimate", "SE")
    manual <- sqrt((sum(residuals(book$lm_cf)^2) +
                    (check["beta"]+check["rho"])^2*sum(d$v_hat^2)) /
                   ((nrow(d)-2)*sum((d$w_hat-mean(d$w_hat))^2)))
    stopifnot(abs(manual-a[4,2]) < 1e-11)
    stopifnot(max(abs(check["beta"]-a[3:5,1])) < 1e-11,
              abs(check["rho"]-a[6,1]) < 1e-11,
              max(abs(check[c("se_iv","se_cf","se_rho")]-a[c(3,5,6),2])) < 1e-11,
              abs(check["sse_gap"]-check["rho_part"]) < 1e-8)
    a
}

iv_draw <- function(n) {
    z <- rnorm(n)
    v <- rnorm(n)
    u <- rnorm(n)
    w <- 0.64*z + sqrt(0.5904)*v
    # Same joint law of (z,w,epsilon) as in the book.
    eps <- (25/41)*sqrt(0.5904)*v + sqrt(73/41)*u
    alt <- iv_fit(z, w, w + eps)
    null <- iv_fit(z, w, w + u)
    het <- iv_fit(z, w, w + z*v*u)
    crit <- qt(0.975,n-3L)
    test <- function(x) c(abs(x["rho"]) > crit*x["se_rho"],
                          abs(x["rho"]) > crit*x["hc0"])
    setNames(c(alt["beta"], alt["se_iv"], alt["se_cf"],
               abs(alt["beta"]-1) <= qt(0.975,n-2L)*alt["se_iv"],
               abs(alt["beta"]-1) <= crit*alt["se_cf"], test(null), test(het)),
             c("beta","iv","cf","cover_iv","cover_cf","null","null_hc","het","het_hc"))
}

iv_runs <- function(n = 10000L, blocks = 40L, reps = 100L, workers = 5L) {
    stopifnot(workers <= 6L)
    draws <- parallel::mclapply(seq_len(blocks), function(j) {
        set.seed(82000L+j)
        replicate(reps, iv_draw(n))
    }, mc.cores = workers, mc.set.seed = FALSE)
    x <- do.call(cbind, draws)
    stopifnot(ncol(x) == blocks*reps, all(is.finite(x)))
    x
}
