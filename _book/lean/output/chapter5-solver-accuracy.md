Are the default fits close enough? We checked the score and dual
inequalities along the sensitivity grid in the chapter. At 1.5 we tried
two rules for stopping the logit. We used NHEFS and the same six streams
to get back the 1,000 resamples in the book. For each logit fit we have
to run four quantile regressions at a given level, one for each
combination of arm and sign. We divide by the full sample size
throughout when we take averages.

    d <- causaldata::nhefs_complete
    X <- model.matrix(~ sex + age + race + education + smokeintensity +
                        smokeyrs + exercise + active + wt71, data=d)
    n <- nrow(X)
    z <- d$qsmk
    levels <- seq(1,2,.1)
    check_arm <- function(G, y, e, count, L) {
      tau <- L/(1+L)
      odds <- (1-e)/e
      w <- count*odds
      b <- suppressWarnings(quantreg::rq.wfit(G, y, tau=tau, weights=w,
                                              method="br"))$coefficients
      q <- drop(G %*% b)
      r <- y-q
      value <- sum(count*(r*(1+L^sign(r)*odds) + q/e))/sum(count/e)
      w <- w/n
      active <- abs(r) < 1e-8
      stopifnot(sum(active) == ncol(G), qr(G[active,])$rank == ncol(G))
      dual <- w*((r < 0)-tau)
      dual[active] <- solve(t(G[active,]), -crossprod(G[!active,],dual[!active]))
      dual <- pmin((1-tau)*w, pmax(-tau*w,dual))
      stopifnot(all(dual >= -tau*w), all(dual <= (1-tau)*w))
      col_error <- max(abs(crossprod(G,dual)))
      gap <- sum(w*(pmax(0,-r) + tau*r)) + sum(dual*y)
      c(value=value, columns=col_error, gap=abs(gap), norm=1+sum(abs(b)))
    }
    check_sample <- function(rows, control, grid) {
      count <- tabulate(rows,nbins=n)
      model <- glm.fit(X[rows,], z[rows], family=binomial(), control=control)
      stopifnot(model$converged)
      p <- plogis(drop(X %*% model$coefficients))
      score <- max(abs(crossprod(X,count*(p-z))))/n
      sapply(grid, function(L) {
        arms <- lapply(0:1, function(a) {
          ix <- which(z == a & count > 0)
          e <- if (a == 1) p[ix] else 1-p[ix]
          sapply(c(-1,1),function(sign)
            check_arm(X[ix,], sign*d$wt82_71[ix], e, count[ix], L))
        })
        endpoints <- (arms[[2]][1,] + arms[[1]][1,2:1])*c(-1,1)
        err <- apply(do.call(cbind,arms)[-1,],1,max)
        c(lower=endpoints[1],upper=endpoints[2],score=score,err,
          scaled=sqrt(n)*max(score,err["columns"],err["gap"]))
      })
    }
    both <- function(rows) {
      cbind(check_sample(rows,glm.control(),levels),
            check_sample(rows,glm.control(epsilon=1e-13,maxit=80),1.5))
    }
    point <- both(seq_len(n))
    original <- point[,c(6,12)]
    colnames(original) <- c("default","tight")
    RNGkind("L'Ecuyer-CMRG")
    set.seed(2026)
    runs <- parallel::mclapply(seq_len(1000), function(i) {
      rows <- sample.int(n,replace=TRUE)
      both(rows)
    },mc.cores=6,mc.set.seed=TRUE)
    all_runs <- simplify2array(runs)
    stopifnot(identical(dim(all_runs), c(7L,12L,1000L)),all(is.finite(all_runs)))
    boot <- all_runs[,c(6,12),]
    dimnames(boot)[[2]] <- colnames(original)
    stopifnot(identical(dim(boot), c(7L,2L,1000L)),all(is.finite(boot)))
    print(original)

    ##              default        tight
    ## lower   1.035369e+00 1.035369e+00
    ## upper   5.725173e+00 5.725173e+00
    ## score   1.443473e-12 1.443473e-12
    ## columns 5.516421e-16 5.516421e-16
    ## gap     4.440892e-16 4.440892e-16
    ## norm    3.688556e+01 3.688556e+01
    ## scaled  5.712213e-11 5.712213e-11

    print(apply(boot[-(1:2),,],1:2,max))

    ##              default        tight
    ## score   1.455936e-07 2.358730e-12
    ## columns 2.942091e-15 3.247402e-15
    ## gap     2.886580e-15 2.664535e-15
    ## norm    7.755139e+01 7.755139e+01
    ## scaled  5.761535e-06 9.334134e-11

We took the sign of the derivative with respect to the fitted quantile
for the sign of the dual variable. We solved for the values at the ties
and projected back into the allowed intervals before checking column
balance. We took the absolute gap since this bounds the one-sided gap
too. Here we used the coefficients we got for the norm. In the proof we
use a fixed population minimizer.

    e <- new.env()
    cache <- Sys.glob(file.path("~/projects/books/causal_econometrics_guide",
                                "sensitivity-analysis_cache/html","msm-nhefs*.rdx"))
    stopifnot(length(cache)==1)
    invisible(lazyLoad(sub("[.]rdx$", "", cache), envir=e))
    stopifnot(identical(e$lambdas,levels),identical(dim(e$boot),c(2L,11L,1000L)))
    replay <- max(abs(all_runs[1:2,1:11,]-e$boot))
    errors <- c("score","columns","gap")
    maximum <- pmax(apply(point[errors,1:11],1,max),
                    apply(all_runs[errors,1:11,],1,max))
    stopifnot(all(maximum <= 1/n))
    print(c(n=n,tolerance=1/n,maximum))

    ##            n    tolerance        score      columns          gap
    ## 1.566000e+03 6.385696e-04 1.455936e-07 4.274359e-15 5.773160e-15

    stopifnot(replay < 1e-8)
    print(c(replay=replay,largest_change=max(abs(boot[1:2,1,]-boot[1:2,2,]))))

    ##         replay largest_change
    ##   5.329071e-15   2.631072e-08

    print(rbind(lower=apply(boot[1,,],1,quantile,.025,names=FALSE),
                upper=apply(boot[2,,],1,quantile,.975,names=FALSE)),digits=12)

    ##              default          tight
    ## lower 0.177521075379 0.177521075399
    ## upper 6.665841383193 6.665841383193

We checked against 1/n for the score, columns and absolute gap each
time. Even at sensitivity one we checked the quantile regressions though
we didn’t need to in the proof. We used all eleven levels for the replay
statistic and just 1.5 for the change in endpoints and the percentile
comparison. With only one sample size we can’t say how fast the errors
go to zero or verify the assumptions on the population.