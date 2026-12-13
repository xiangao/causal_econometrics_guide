We check how interpolation affects coverage at a fixed sensitivity
level. First we hold the study and all 1,000 refits fixed and recompute
the two endpoints. Then we calculate the sampling coverage of a point
under a Gaussian limit for the estimation and resampling errors. The
second calculation uses no study data.

## Saved NHEFS refits

We read the R book’s cached `msm-nhefs` chunk from
`sensitivity-analysis.qmd`. Each resample supplies lower and upper
estimates in kg at 11 sensitivity levels. We sort each series
separately. R’s default quantile uses position 1 + 999p, counting from
one. The lower and upper positions are 25.975 and 975.025. We compare
them with positions 25 and 976.

    root <- path.expand("~/projects/books/causal_econometrics_guide")
    cache <- Sys.glob(file.path(root, "sensitivity-analysis_cache/html", "msm-nhefs*.rdx"))
    stopifnot(length(cache) == 1L)
    e <- new.env()
    invisible(lazyLoad(sub("[.]rdx$", "", cache), envir=e))
    stopifnot(identical(dim(e$boot), c(2L,11L,1000L)), all(is.finite(e$boot)))
    a <- apply(e$boot[1,,], 1, sort)
    b <- apply(e$boot[2,,], 1, sort)
    x <- data.frame(Lambda=e$lambdas,
                    lower=(a[25,] + 39*a[26,])/40,
                    upper=(39*b[975,] + b[976,])/40,
                    rank25=a[25,], rank976=b[976,])
    stopifnot(max(abs(x$lower - apply(a,2,quantile,.025))) < 1e-12,
              max(abs(x$upper - apply(b,2,quantile,.975))) < 1e-12,
              max(abs(x$lower - e$msm_table$ci_lower)) < 1e-12,
              max(abs(x$upper - e$msm_table$ci_upper)) < 1e-12,
              all(x$rank25 <= x$lower), all(x$upper <= x$rank976))
    print(round(x, 5), row.names=FALSE)

    ##  Lambda    lower   upper   rank25 rank976
    ##     1.0  2.35389 4.32044  2.33777 4.32711
    ##     1.1  1.82495 4.86243  1.82313 4.87200
    ##     1.2  1.35538 5.37091  1.33507 5.37280
    ##     1.3  0.92945 5.83199  0.91491 5.85227
    ##     1.4  0.53598 6.25938  0.53014 6.26197
    ##     1.5  0.17752 6.66584  0.16781 6.66698
    ##     1.6 -0.15696 7.04640 -0.16745 7.04774
    ##     1.7 -0.47953 7.40372 -0.48994 7.41401
    ##     1.8 -0.77983 7.74394 -0.78616 7.76351
    ##     1.9 -1.06315 8.07884 -1.07111 8.08991
    ##     2.0 -1.33331 8.39055 -1.33481 8.39657

    with(x, c(default=max(Lambda[lower>0]), outward=max(Lambda[rank25>0])))

    ## default outward
    ##     1.5     1.5

The largest grid value with a positive lower endpoint is 1.5 for both
rules. At 1.5 the lower endpoint falls by 0.00971 kg and the upper
endpoint rises by 0.00113 kg when we use ranks 25 and 976.

## Gaussian reference calculation

Let the population bounds coincide and the refits coincide, as at
sensitivity one. In the limit the reflected estimation error Z0 and the
1,000 centered refit errors are independent standard normals after
scaling. For sorted refit errors Z(25) and Z(26), a lower miss occurs
when Z0 is below their weighted average. We integrate the standard
normal distribution function at this average. Symmetry gives the same
probability for an upper miss. The two misses are disjoint.

Transforming the draws by the standard normal distribution function
gives independent uniforms before sorting. Their 26th order statistic U
has a beta(26,975) distribution. Given U, the 25 smaller values have the
order statistics of independent uniforms on (0,U). Their maximum divided
by U therefore has a beta(25,1) distribution independent of U. We
integrate over both variables and check the extreme weights against the
exact rank probabilities.

    tail_prob <- function(r, tol) {
      quad <- function(f) integrate(f, 0, 1, rel.tol=tol, abs.tol=tol/100,
                                   subdivisions=500L)$value
      quad(function(u) dbeta(u,26,975) * vapply(u, function(z)
        quad(function(v) dbeta(v,25,1) *
               pnorm((1-r)*qnorm(z*v) + r*qnorm(z))), numeric(1)))
    }
    p <- tail_prob(39/40, 1e-10)
    stopifnot(abs(tail_prob(0, 1e-10) - 25/1001) < 1e-11,
              abs(tail_prob(1, 1e-10) - 26/1001) < 1e-11,
              abs(tail_prob(39/40, 1e-8) - p) < 1e-10,
              25/1001 < p, p < 26/1001)
    print(c(one_tail=p, coverage=1-2*p, outward=951/1001), digits=10)

    ##      one_tail      coverage       outward
    ## 0.02594824142 0.94810351716 0.95004995005

The interpolated interval covers the point with probability 94.8104% in
this calculation. Ranks 25 and 976 give 95.0050%. These probabilities
describe the stipulated limiting experiment. The calculation does not
establish a Gaussian limit or conditional bootstrap consistency for the
fitted sensitivity bounds. The number of resamples stays fixed as the
study grows.
