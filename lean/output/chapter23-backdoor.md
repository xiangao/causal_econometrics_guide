We check the fitted AIPW interval in the `backdoor-sim` chunk of
`graph-to-estimate.qmd` in the local R manuscript. Its code is unchanged
from commit `9068c14`. We draw 2,000 independent observations. The
covariate $X$ and noise $E$ are independent standard normals.
Conditional on $X$, we draw $A$ with probability $\Lambda(X)$
independently of $E$. We set $Y=2A+X+E/2$. Our target is 2. We replay
the original 500 resamples with seed 99 and fit both regressions on the
same resampled rows.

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
$n^{1/4}$ to tend to zero in probability on such samples. We now compare
a sufficient score rule with the deviance rule used by the chapter.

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

## A sufficient score rule

Let $L_n$ denote the sum of absolute averaged residuals above. In each
resample check the design inequality with a fixed $\kappa>0$ and require
$L_n\leq 1/\sqrt n$. On a pass,

$$
n^{1/4}L_n\leq n^{-1/4}\longrightarrow0.
$$

For each fixed resample index, assume the probability of failing either
check tends to zero under the joint law of the study and the resampling
indices. Then the probability that the scaled loss exceeds any fixed
positive threshold is eventually bounded by the failure probability. The
Lean theorem
[Solver.ofScoreCheck](../oracle-clt/ProfileInference/BackdoorSolver.lean)
uses this argument. It allows arbitrary measurable coefficient values on
failures. Under the same sampling and outcome assumptions as
`fitted500`, `checked500` gives the same percentile limit.

We illustrate the test with $\kappa=0.001$ on the original 500
resamples. The smaller eigenvalue bound is sufficient for the design
check.

``` r
passes <- run$draws["information",] >= 0.001 &
          run$draws["tolerance",] <= 1/sqrt(2000)
stopifnot(all(passes))
print(c(passed = sum(passes), failed = sum(!passes), limit = 1/sqrt(2000)))
```

    ##       passed       failed        limit
    ## 500.00000000   0.00000000   0.02236068

This is a diagnostic at one sample size. A solver can use the score
bound as a stopping criterion. Applying the theorem would still require
showing that the joint failure probability tends to zero.

## What does the default logit fit check?

The chapter calls `glm` with the default binomial family and controls.
We examine its iteratively reweighted least squares calculation under
the population law above. At the first step the starting mean is
$(A+1/2)/2$. Hence the working weight is constant and the working
response is $(2A-1)(\log 3+4/3)$. Symmetry keeps the population
intercept at zero. With $p(x)=\Lambda(x)$, the first slope and
subsequent iterations are

$$
b_1=(\log 3+4/3)E[X(2p(X)-1)],\qquad
g(b)=E[X\{p(bX)-p(X)\}],\qquad
b_{k+1}=b_k-\frac{g(b_k)}{g'(b_k)}.
$$

The slope score is $g(b)$. For total deviance $D_k$ at step $k$, R tests
$|D_k-D_{k-1}|/(0.1+|D_k|)<10^{-8}$. After division by $n$, the additive
term vanishes. We use the population deviance per observation

$$
D(b)=2E[\log(1+\exp(bX))-bXp(X)].
$$

We integrate over $[-12,12]$ and repeat over $[-10,10]$. As a separate
check we give `glm.fit` a weighted grid with both responses at each
covariate value, explicitly retaining the binary starting means. The
deterministic grid approximates the joint law.

``` r
stopifnot(glm.control()$epsilon == 1e-8, glm.control()$maxit == 25)
path <- population_logit()
short <- population_logit(10)
grid <- grid_logit()
stopifnot(nrow(path) == 3L, nrow(short) == 3L, grid$step == 3L,
          max(abs(path$score - short$score)) < 1e-14,
          abs(grid$score - tail(path$score, 1)) < 1e-14,
          abs(grid$slope - tail(path$slope, 1)) < 1e-13)
print(path, digits = 15)
```

    ##   step             slope               change                 score
    ## 1    1 1.004981898317256 5.20081960905202e-01  7.16989250920385e-04
    ## 2    2 0.999989410037426 2.98152350198451e-06 -1.52733873380900e-06
    ## 3    3 0.999999999952253 1.34912945474104e-11 -6.88633665281528e-12

``` r
print(grid, digits = 15)
```

    ##   step            slope                 score
    ## 1    3 0.99999999995225 -6.88675354893288e-12

The relative deviance change falls from about $2.98\times10^{-6}$ at
step two to $1.35\times10^{-11}$ at step three. The third slope score is
about $-6.89\times10^{-12}$. A fixed nonzero limit would violate the
score rate however small its magnitude. These are numerical results. We
can also see why exact arithmetic leaves a nonzero score.

## Why a fixed iteration cap matters

Here we study real arithmetic with ordinary Newton updates. This
argument is separate from the Lean proof. Integration by parts under the
standard normal law gives

$$
b_1=\tfrac12(\log 3+4/3)E[\operatorname{sech}^2(X/2)].
$$

For $t\geq0$, $t-t^3/3\leq\tanh t\leq t$ follows by integrating
$1-\tanh^2 t$. Squaring the lower bound where it is nonnegative and
using zero elsewhere gives $\tanh^2 t\geq t^2-2t^4/3$. Integrating
$1-\tanh^2 t$ twice now gives $\log\cosh t\leq t^2/2-t^4/12+t^6/45$.
Thus

$$
\operatorname{sech}^2(X/2)\geq
 e^{-X^2/4}(1+X^4/96-X^6/1440).
$$

The tilted normal density has variance $2/3$ after normalization. Its
fourth and sixth moments give

$$
1.003 < \tfrac12(\log 3+4/3)\sqrt{2/3}(1+1/72-1/324)\leq b_1 < 1.22.
$$

The upper bound follows from $\operatorname{sech}^2\leq1$. For $b>0$ the
score is strictly increasing and strictly concave, since
$g'(b)=E[X^2 p'(bX)]>0$ and $X^3 p''(bX)<0$ for $X\ne0$. The root is 1.
As $p'\leq1/4$, we have $g(b_1)<0.055$. Using $\cosh t\leq e^{t^2/2}$
gives $g'(b_1)\geq(1+b_1^2/2)^{-3/2}/4>0.10$. Thus $b_2>0$. Strict
concavity puts the tangent's zero strictly below 1 at every positive
point other than 1. All subsequent iterates increase toward 1 without
reaching it.

For any fixed step, the empirical update converges in probability to the
population update. The initial weighted moments obey the law of large
numbers. On bounded coefficient sets the score and Hessian are Lipschitz
with integrable bounds proportional to $(1+|X|)^3$, and each population
Hessian is positive definite. This lets us substitute the previous
iterate and invert the Hessian at every fixed step. For a row resample
the same averages converge because their conditional variance is the
empirical variance divided by $n$, and the normal law supplies the
required moments.

With at most 25 updates the minimum absolute population score over the
possible stopping steps is positive. Convergence at finitely many steps
therefore precludes convergence of the stopped score to zero in this
idealized algorithm. A fixed cap can matter even if the numerical
discrepancy is negligible. This argument concerns the sufficient rate in
`fitted500`. We have not derived a coverage error for the chapter's
floating-point fit.
