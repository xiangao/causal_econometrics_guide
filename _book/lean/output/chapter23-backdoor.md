We check the fitted AIPW interval in the `backdoor-sim` chunk of
`graph-to-estimate.qmd` at R book commit `9068c14`. We draw 2,000
independent observations. The covariate $X$ and noise $E$ are
independent standard normals. Conditional on $X$, we draw $A$ with
probability $\Lambda(X)$ independently of $E$. We set $Y=2A+X+E/2$. Our
target is 2. We replay the original 500 resamples with seed 99 and fit
both regressions on the same resampled rows.

## Estimation error

In each sample let $d$ be the two logistic coefficients and three
least-squares coefficients minus their population values $(0,1,0,2,1)$.
Write $D$ for the largest absolute error. Let $s=2A-1$, $q=-sX$,
$W=s(1+\exp q)$ and $e=Y-2A-X$. The oracle score is $2+We$. Its gradient
with respect to the coefficients at the truth is

$$
G=(-e\exp q, -Xe\exp q, -W, 1-WA, -WX).
$$

For $D\leq1$, Lean bounds the absolute error after subtracting the
linear term $Gd$ from the fitted minus oracle score by

$$
D^2 \exp(q+2+|X|)(2+|X|)^2(1+|e|).
$$

We check this inequality separately for every row. The table reports
averages of the score, linear term, remainder and bound. For each column
the last row takes the maximum absolute average over the 500 resamples.
Those maxima can occur in different draws.

``` r
source("../code/chapter23_percentiles.R")
source("../code/chapter23_backdoor.R")
run <- check_backdoor_resamples(chapter23_replay())
tab <- rbind(study = run$study, maximum = apply(abs(run$draws), 1, max))
knitr::kable(tab[,1:5], digits = 7, format = "pipe")
```

              estimate     oracle      linear    remainder       bound
  --------- ---------- ---------- ----------- ------------ -----------
  study       1.989851   1.989863   0.0008763   -0.0008883    3.963785
  maximum     2.072413   2.075556   0.0271183    0.0131571   36.051467

``` r
run$difference
```

    ## [1] 4.440892e-16

The last number is the maximum absolute difference between the chapter's
fitted AIPW estimate and our expression in the study and all 500
resamples. The upper bound on the remainder is loose. Its role is to
show that the error is quadratic in $D$ with an integrable coefficient.

## Checking the fitting equations

Write $z=(1,X)$ and $v=(1,A,X)$. We average the five residuals
$z(\hat p-A)$ and $v(\hat m-Y)$, using the fitted treatment probability
and fitted outcome at the observed treatment. We report the largest
absolute component and the sum of their absolute values. Both
regressions use the full resample size in the denominator.

To check the design condition, take $b(X)=\Lambda(-1-2|X|)$. We
calculate the smaller of the minimum eigenvalues of the empirical
second-moment matrices of $b(X)z$ and $v$. This lower bounds the
weighted quadratic form relative to the squared maximum coefficient
error. The calculation also checks the deterministic inequality of
`scoreBound` in every sample.

``` r
print(tab[,c("coefficient_error", "equation_error", "tolerance")], digits = 6)
```

    ##         coefficient_error equation_error   tolerance
    ## study            0.107061    7.43483e-10 8.23002e-10
    ## maximum          0.293952    5.26369e-09 5.85383e-09

``` r
print(c(study = run$study[["information"]],
        weakest = min(run$draws["information",])), digits = 7)
```

    ##       study     weakest
    ## 0.001941781 0.001860264

Theorem `fitted500` requires some fixed positive lower bound that holds
with probability tending to one, and the sum of absolute residuals times
$n^{1/4}$ to tend to zero in probability on such samples. These checks
cover one study and its resamples. They cannot establish either rate for
future fits. In particular, we make no claim about the stopping rule in
`glm.fit` along a growing sequence of studies.

## Reference values

We compare the standard error from the population variance with the
empirical standard deviation of the oracle scores divided by the square
root of the study size. The last entry is the standard deviation of the
500 fitted estimates.

``` r
variance <- (1+exp(1/2))/2
check <- integrate(function(x) (2+exp(x)+exp(-x))*dnorm(x)/4,
                   -12, 12, rel.tol = 1e-11)$value
stopifnot(abs(variance-check) < 1e-10)
print(c(variance = variance, population_se = sqrt(variance/2000),
        oracle_se = run$study[["oracle_se"]], refit_sd = sd(run$draws["estimate",])),
      digits = 7)
```

    ##      variance population_se     oracle_se      refit_sd
    ##    1.32436064    0.02573286    0.02646683    0.02687921

The quadrature truncates the normal integral at twelve standard
deviations for numerical stability. Lean evaluates the full integral
analytically. Under the stated assumptions the fixed-500 coverage
calculation is the same as for the front-door interval. The [rank
calculation](chapter23-percentiles.md) gives 94.6269% by integration in
the limiting experiment.
