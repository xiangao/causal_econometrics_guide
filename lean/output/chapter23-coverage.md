We estimate coverage for the chapter’s percentile bootstrap. Each
dataset contains 3,000 independent subjects. An unobserved standard
normal variable affects treatment uptake and the outcome. Treatment
affects mediator uptake, and the outcome rises by 1.5 units when the
mediator changes from zero to one. The target is the population
intervention contrast.

    generate <- function() {
      n <- 3000L
      u <- rnorm(n)
      a <- as.integer(runif(n) < plogis(u))
      m <- as.integer(runif(n) < plogis(0.5 + 2*a))
      y <- 1.5*m + 2*u + 0.5*rnorm(n)
      list(a=a, cell=1L+2L*a+m, y=y)
    }
    truth <- 1.5*(plogis(2.5)-plogis(0.5))
    estimate <- function(data, idx) {
      cell <- data$cell[idx]
      counts <- tabulate(cell, 4L)
      if (any(counts == 0L)) return(NA_real_)
      means <- as.vector(rowsum(data$y[idx], cell, reorder=TRUE))/counts
      p <- sum(counts[3:4])/length(idx)
      uptake <- counts[4]/sum(counts[3:4]) - counts[2]/sum(counts[1:2])
      uptake*((1-p)*(means[2]-means[1]) + p*(means[4]-means[3]))
    }
    interval <- function(data) {
      n <- length(data$y)
      reps <- replicate(500, estimate(data, sample.int(n, replace=TRUE)))
      stopifnot(all(is.finite(reps)))
      unname(quantile(reps, c(.025, .975)))
    }
    set.seed(2)
    book <- generate()
    set.seed(77)
    stopifnot(round(estimate(book, seq_along(book$y)), 3) == .499,
              all(round(interval(book), 3) == c(.432, .577)))

We repeat the chapter’s 500-resample interval on 500 new datasets. The
simulation assigns each dataset its own seed and retains the default
percentile interpolation used in the chapter.

    run <- function(seed) {
      set.seed(seed)
      ci <- interval(generate())
      c(covered=ci[1] <= truth && truth <= ci[2], width=diff(ci))
    }
    results <- parallel::mclapply(10001:10500, run, mc.cores=6)
    stopifnot(all(vapply(results, is.numeric, logical(1))))
    results <- do.call(rbind, results)
    hits <- sum(results[, "covered"])
    coverage <- hits/nrow(results)
    print(c(datasets=nrow(results), hits=hits, coverage=coverage,
            mcse=sqrt(coverage*(1-coverage)/nrow(results)),
            mean_width=mean(results[, "width"])))

    ##     datasets         hits     coverage         mcse   mean_width 
    ## 500.00000000 468.00000000   0.93600000   0.01094568   0.14905629
