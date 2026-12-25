Does interpolating between two order statistics make any difference for
coverage at a given sensitivity level? I took the same study and the
same 1,000 refits and calculated both endpoints again. Then I put the
data aside and worked out how often we cover a point if we start with
the Gaussian limit for both errors, estimation and resampling.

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

I can go up to 1.5 on the grid either way and still get a positive lower
endpoint. At 1.5 using ranks 25 and 976 I get 0.00971 kg less at the
bottom and 0.00113 kg more at the top.

## Gaussian reference calculation

Suppose we have just one population value and get the same refits for
both ends as we do at sensitivity one. Write Z0 for minus the estimation
error. After scaling we have independent standard normals for Z0 and the
1,000 centered refit errors in the limit. When do we miss on the low
side? When Z0 falls below the weighted average of Z(25) and Z(26), the
two ordered errors. We average the standard normal distribution function
at this value. By symmetry we get the same probability at the other end.
We can’t miss at both ends.

Before ordering we can apply the normal distribution function to each
draw to get independent uniforms. Call the 26th smallest U. It has a
beta(26,975) distribution. Given U the 25 below it are distributed as
ordered independent uniforms on (0,U). Divide the largest of these by U
and we have a beta(25,1) independent of U. I integrated over both and
checked my answer at the extreme weights where I knew the exact rank
probabilities.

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

I get 94.8104% interpolating and 95.0050% just taking ranks 25 and 976.
Recall I kept the number of resamples fixed as I increased the study
size and assumed the limiting experiment. I haven’t shown we have a
Gaussian limit or a conditionally consistent bootstrap for the
sensitivity bounds we fitted.