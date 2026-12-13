# Exact finite populations for Chapter 14, Equations 1 and 2.
# p, share and t are dyadic in the notebook. The regression uses floating point.
iv_population <- function(p, share, t, reverse) {
    stopifnot(p > 0, p < 1, share > 0, share <= 1, t >= 0, t <= 1)
    x <- expand.grid(u = 0:1, group = c("C", "A", "N"), z = 0:1,
                     stringsAsFactors = FALSE)
    x <- transform(x,
        mass = ifelse(z == 1, p, 1-p) * ifelse(group == "C", share, (1-share)/2) / 2,
        w0 = as.numeric(group == "A"), w1 = as.numeric(group != "N"),
        y0 = ifelse(group == "C", if (reverse) 1-u else u,
                    ifelse(group == "A", 1-t, 1/2)),
        y1 = ifelse(group == "C", (1+u)/2, ifelse(group == "A", 1/2, t)))
    x <- transform(subset(x, mass > 0), w = ifelse(z == 1, w1, w0))
    transform(x, y = ifelse(w == 1, y1, y0), gain = y1-y0)
}

iv_table <- function(x) {
    # Include zero cells. Preserve a common set of outcome levels.
    stopifnot(all(x$y %in% c(0, 0.5, 1)))
    xtabs(mass ~ z + w + factor(y, levels = c(0, 0.5, 1)), data = x)
}

iv_check <- function(x) {
    stopifnot(sum(x$mass) == 1, all(x$w1 >= x$w0))
    with(x, {
        avg <- function(v, keep = rep(TRUE, length(z)))
            sum(mass[keep]*v[keep])/sum(mass[keep])
        change <- function(v) avg(v, z == 1) - avg(v, z == 0)
        cov_z <- function(v) avg(v*z) - avg(v)*avg(z)
        slope <- function(v) unname(coef(lm(v ~ z, weights = mass))[2L])
        stage <- change(w)
        ctype <- group == "C"
        late <- avg(gain, ctype)
        lo <- avg(w*y, z == 1) - avg((1-w)*y + w, z == 0)
        hi <- lo + 1 - stage
        stopifnot(stage == avg(ctype), stage > 0,
                  stage == 1 - avg(1-w, z == 1) - avg(w, z == 0),
                  change(y)/stage == late, cov_z(y)/cov_z(w) == late,
                  abs(slope(w)-stage) < 1e-12, abs(slope(y)-change(y)) < 1e-12,
                  abs(slope(y)/slope(w)-late) < 1e-12,
                  avg(gain) >= lo, avg(gain) <= hi)
        # Singleton events suffice on this support.
        for (a in c(0, 0.5, 1)) {
            stopifnot(change(w*(y == a))/stage == avg(y1 == a, ctype),
                      -change((1-w)*(y == a))/stage == avg(y0 == a, ctype))
        }
        c(stage = stage, ITT = change(y), LATE = late, harmed_C = avg(gain < 0, ctype),
          lower = lo, ATE = avg(gain), upper = hi)
    })
}

iv_grid <- function() {
    grid <- expand.grid(p = c(1/8, 1/2, 7/8), share = c(1, 1/2, 1/8),
                        t = (0:8)/8, reverse = c(FALSE, TRUE))
    rows <- lapply(seq_len(nrow(grid)), function(i) {
        g <- grid[i, ]
        x <- do.call(iv_population, as.list(g))
        reference <- iv_population(g$p, g$share, 0, FALSE)
        r <- iv_check(x)
        stopifnot(identical(iv_table(x), iv_table(reference)),
                  r["harmed_C"] == g$reverse/2,
                  r["ATE"] == r["lower"] + g$t*(1-g$share))
        r
    })
    cbind(grid, do.call(rbind, rows))
}
