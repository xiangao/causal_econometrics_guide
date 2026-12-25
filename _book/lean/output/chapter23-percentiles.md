We check the two intervals in `graph-to-estimate.qmd` at R book commit
`9068c14`. We hold the number of resamples at 500 as the number of
people grows. We first check the ranks on the published samples. We then
calculate the probability of coverage in the Gaussian limiting
experiment.

## Replaying the two intervals

In the backdoor simulation we draw 2,000 observations with a standard
normal covariate, logistic treatment assignment and an additive
treatment effect of two. In the front-door simulation we draw 3,000
observations with an unmeasured standard normal common cause of
treatment and outcome. The mediator is binary. Its probability is
$\Lambda(0.5+2A)$, and changing the mediator raises the outcome by 1.5.
Both simulations add independent normal noise with standard deviation
0.5.

We use the chapter's original data and bootstrap chunks. R counts
positions from one. Its default quantile interpolates at positions
$1+499p$, or 13.475 and 487.525. The last two columns show what happens
if we move the endpoints out to integer ranks.

``` r
source("../code/chapter23_percentiles.R")
book <- chapter23_replay()
check <- rbind(Backdoor = c(estimate = book$aipw, rank_check(book$boot_bd)),
               Frontdoor = c(estimate = book$est_fd, rank_check(book$boot_fd)))
stopifnot(all(round(check[,1:3],3) ==
                rbind(c(1.990,1.942,2.043), c(.499,.432,.577))))
knitr::kable(check, digits = 6, format = "pipe")
```

                estimate      lower      upper     rank13    rank488
  ----------- ---------- ---------- ---------- ---------- ----------
  Backdoor      1.989851   1.941810   2.043182   1.941565   2.043491
  Frontdoor     0.499049   0.432126   0.576932   0.432063   0.578452

Why do we have to use exactly the same indices? In the front-door proof
we get the four cell means by dividing each cell’s outcome total per
sample observation by the fraction in that cell. All eight numbers
change together. We checked against the nested sums in the book on the
original data and in every resample.

``` r
set.seed(77)
fd <- book$data_fd
again <- replicate(500, cell_estimate(fd[sample.int(nrow(fd), replace = TRUE), ]))
err <- max(abs(c(cell_estimate(fd), again) - c(book$est_fd, book$boot_fd)))
stopifnot(err < 1e-12)
err
```

    ## [1] 2.220446e-15

## Limiting coverage

Theorem `frontDoor500` uses iid rows, finite third absolute outcome
moment, four positive population cell probabilities, a common within-arm
outcome contrast for the mediator, and nonzero variance of the linear
approximation. Under the chapter's structural assumptions the target is
the intervention effect. The probability of a missing cell among all 500
draws tends to zero conditionally for almost every study sequence by
`fullCells`. The calculation below applies to any estimator with the
same joint Gaussian limit. Replaying an interval on a single study gives
no proof of this limit.

After scaling, the reflected study error and the 500 centered bootstrap
errors are independent standard normals in the limit. Let $U$ be the
14th smallest transformed draw after applying the standard normal
distribution function. It has a beta$(14,487)$ distribution. Conditional
on $U$, the preceding 13 values are distributed as the sorted values of
13 uniform draws on $(0,U)$. Their maximum is $UV$, with $V$ independent
of $U$ and beta$(13,1)$.

We integrate $\Phi((1-r)\Phi^{-1}(UV)+r\Phi^{-1}(U))$ with $r=19/40$.
This gives the probability of missing on the lower side. Symmetry gives
the same probability on the upper side. We verify the integral at the
two adjacent ranks and at two quadrature tolerances.

``` r
p <- gaussian_tail(19/40)
stopifnot(abs(gaussian_tail(0) - 13/501) < 1e-11,
          abs(gaussian_tail(1) - 14/501) < 1e-11,
          abs(gaussian_tail(19/40, 1e-8) - p) < 1e-10,
          13/501 < p, p < 14/501)
print(c(lower = 473/501, interpolated = 1-2*p, outward = 475/501), digits = 10)
```

    ##        lower interpolated      outward
    ## 0.9441117764 0.9462691473 0.9481037924

Lean bounds the limiting coverage between $473/501$ and $475/501$.
Numerical integration gives 94.6269%. Taking ranks 13 and 488 gives
exactly $475/501$, or 94.8104%. The earlier study of 500 simulated
datasets at sample size 3,000 found 93.6% front-door coverage, with
Monte Carlo standard error 1.09 percentage points. The gap of about one
percentage point is smaller than that simulation's standard error.
