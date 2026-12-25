We examine Equations 16--18 and chunks `did13` through `did15` of
`did.qmd` in the R book at `9068c14`. We ask which regression each
estimator solves, how closely the package optimizes the weights, and
what inference is available with one treated state. The [R
calculations](../code/did_synthetic.R) use the installed `synthdid` code
and compare its results with the book caches.

## The panel

For California we have 19 years before the tax increase and 12
afterwards if we count 1989 as the first year after the increase. We use
annual sales of cigarettes in packs per capita from 1970 through 2000
and have 38 states to choose from in constructing a synthetic
California.

``` r
library(synthdid)
source("../code/did_synthetic.R")
book <- path.expand("~/projects/books/causal_econometrics_guide")
cached <- function(label) {
  f <- list.files(file.path(book,"did_cache/html"),
                  paste0("^",label,"_.*[.]rdx$"),full.names=TRUE)
  stopifnot(length(f)==1)
  e <- new.env()
  lazyLoad(sub("[.]rdx$","",f),e)
  e
}
sha <- packageDescription("synthdid")$RemoteSha
stopifnot(sha=="70c1ce3eac58e28c30b67435ca377bb48baa9b8a")
print(c(R.version.string,sha,
        sapply(c("synthdid","quadprog","gmp"),function(x) as.character(packageVersion(x)))))
```

    ##
    ##             "R version 4.6.2 (2026-10-29)"
    ##
    ## "70c1ce3eac58e28c30b67435ca377bb48baa9b8a"
    ##                                   synthdid
    ##                                    "0.0.9"
    ##                                   quadprog
    ##                                    "1.5.8"
    ##                                        gmp
    ##                                  "0.7.5.1"

``` r
data(california_prop99)
s <- panel.matrices(california_prop99)
Y <- s$Y
N0 <- s$N0
T0 <- s$T0
stopifnot(identical(s,cached("did13")$setup),N0==38,T0==19,
          rownames(Y)[39]=="California",identical(colnames(Y),as.character(1970:2000)),
          all(s$W==((row(Y)>N0)&(col(Y)>T0))))
fits <- list(DiD=did_estimate(Y,N0,T0),SC=sc_estimate(Y,N0,T0),
             SDiD=synthdid_estimate(Y,N0,T0))
theta <- vapply(fits,as.numeric,numeric(1))
stopifnot(max(abs(theta-unlist(cached("did15")$estimates)))<1e-9)
print(theta)
```

    ##       DiD        SC      SDiD
    ## -27.34911 -19.61966 -15.60383

## What does the second regression estimate?

We hold first-stage weights fixed. Let $G_i$ indicate a treated state
and $P_t$ a post-treatment year. We use the weighted treated mean minus
the weighted donor mean at each date. Write $B$ and $A$ for the weighted
pre and post averages of these gaps. We normalize separately within each
group. With unit and date effects the unique minimizing treatment
coefficient is $A-B$. With date effects alone it is $A$. The [Lean
proof](../oracle-clt/ProfileInference/SynthObjective.lean) constructs a
minimizer and gives the entire profiled loss.

What if I multiply all the weights for one arm by the same positive
number? I should get the same coefficient. I can do this for each arm
and each period group separately. I use weighted QR on the cells with
positive weights. I also add one to the slope and fit the nuisance
effects again. The increase in minimized loss should give me the
quadratic coefficient I calculated above. I report the largest absolute
difference I get on these checks and the comparison with the package in
the error column.

``` r
checks <- do.call(rbind,lapply(names(fits),function(m)
  regression_check(Y,N0,T0,fits[[m]],unit=m!="SC")))
rownames(checks) <- names(fits)
print(signif(checks,7))
```

    ##        package regression      post subtracted curvature zeroCells        error
    ## DiD  -27.34911  -27.34911 -41.70811  -14.35900      0.25         0 3.599898e-14
    ## SC   -19.61966  -19.61966 -19.61966    0.00000      6.00       961 2.303935e-11
    ## SDiD -15.60383  -15.60383 -40.95625  -25.35242      0.25       774 5.151435e-14

``` r
gap <- function(w) drop(c(-w,1)%*%Y)
effect <- function(w,l) sum(gap(w)*c(-l,rep(1/12,12)))
sc <- attr(fits$SC,"weights")
sdid <- attr(fits$SDiD,"weights")
print(c(sc_with_unit_effects=effect(sc$omega,rep(1/T0,T0)),
        sdid_without_unit_effects=effect(sdid$omega,rep(0,T0))))
```

    ##      sc_with_unit_effects sdid_without_unit_effects
    ##                 -19.51634                 -40.95625

The synthetic DiD donors leave a pre-treatment gap of about $-25.35$
packs. The unit effects remove that gap. Comparing the two synthetic
coefficients alone cannot isolate the role of the unit effects because
the donor weights also differ. In the SC row zero denotes the amount
subtracted. The pre-treatment data still determine the donors.

## What matches before 1989?

The plot in the book uses the default `overlay=0`. We distinguish
agreement in levels from agreement after removing an intercept. The raw
gap is California sales less the donor average. The centered root mean
square removes the simple pre-treatment mean gap. The bottom panel
instead removes the adjustment used by the estimator.

``` r
stopifnot(formals(synthdid_plot)$overlay==0)
dir.create("../saved_figs",showWarnings=FALSE)
gaps <- gap_figure(Y,N0,T0,fits,"../saved_figs/chapter12-synthetic.png")
print(round(gaps,4))
```

    ##       preMean  rawRMS centeredRMS subtract postAdjusted
    ## DiD  -14.3590 16.0439      7.1572 -14.3590     -27.3491
    ## SC    -0.1033  1.6648      1.6616   0.0000     -19.6197
    ## SDiD -24.8350 24.8952      1.7300 -25.3524     -15.6038

![Annual gaps in packs per capita, before and after the regression
adjustment.](../saved_figs/chapter12-synthetic.png)

Before the tax, the synthetic control gap averages $-0.10$ packs. The
synthetic DiD gap averages $-24.84$ and remains negative in every
pre-treatment year. Removing the respective means gives root mean
squared gaps of 1.66 and 1.73 packs. The two synthetic series track
changes about equally well. Only synthetic control tracks the level
closely.

## Did the weights minimize their objectives?

We use the package version printed above. The donor regression predicts
California's pre-treatment trajectory from state trajectories. The time
regression predicts each donor's post-treatment average from its
pre-treatment outcomes. Both synthetic DiD regressions include an
intercept, which we profile out by centering. Synthetic control omits
that intercept. With $m$ rows in the resulting matrix $A$, both programs
minimize $$
L(x)=\|Ax-b\|^2+\eta\|x\|^2,\qquad
\eta=m\zeta^2,\qquad x\geq 0,\quad \mathbf 1'x=1.
$$ We use the fitted tuning constants. We independently implement the
two Frank--Wolfe passes using the Gram matrix. The first pass starts at
uniform weights and runs at most 100 iterations. We drop weights no
larger than one quarter of the largest and renormalize. The second pass
runs at most 10,000 iterations. Both stop when the decrease in $L/m$
falls below or equals the squared tolerance. [Lean verifies the clipped
line search](../oracle-clt/ProfileInference/SynthStep.lean).

``` r
problems <- list(SC=weight_problem(Y,N0,T0,fits$SC),
                 SDiD=weight_problem(Y,N0,T0,fits$SDiD),
                 time=weight_problem(Y,N0,T0,fits$SDiD,TRUE))
replay <- do.call(rbind,Map(replay_fw,problems,lapply(fits[c(2,3,3)],attr,"opts")))
print(replay)
```

    ##             error steps
    ## SC   1.322813e-13 10000
    ## SDiD 6.036838e-16 10000
    ## time 1.687539e-14     5

``` r
stopifnot(max(replay[,"error"])<1e-9,
          all(replay[,"steps"]==vapply(problems,function(p) p$steps,numeric(1))))
```

We use `quadprog` to propose a support. We then solve the restricted
linear system in rational arithmetic and verify all equality and
inequality conditions using `gmp`. This is exact for the supplied
double-precision design, response and penalty, including the preceding
rounding in centering and tuning. The reported estimates use the
solutions converted back to doubles.

For $g=A'(Ax-b)+\eta x$, feasibility and $g_i\geq\nu$ with equality on
every positive coordinate certify a unique optimum when $\eta>0$. For a
feasible iterate the
[bound](../oracle-clt/ProfileInference/SynthKKT.lean) on excess loss is
$2(x'g-\min_i g_i)$. We divide both the actual gap and this bound by
$m$. The table counts positive weights before and after solving, then
gives the sum of absolute changes.

``` r
sol <- lapply(problems,certify_weights)
print(signif(do.call(rbind,lapply(sol,function(x) x$info)),6))
```

    ##      steps active optimal          L1     lossGap       upper
    ## SC   10000      7       6 1.33580e-02 2.79945e-02 4.41321e-02
    ## SDiD 10000     28      27 8.90128e-03 1.60506e-02 4.66046e-02
    ## time     5      3       3 2.48818e-07 2.70006e-13 3.31954e-06

``` r
opt <- c(SC=effect(sol$SC$w,rep(0,T0)),SDiD=effect(sol$SDiD$w,sol$time$w))
print(cbind(package=theta[-1],optimum=opt,change=opt-theta[-1]))
```

    ##        package   optimum       change
    ## SC   -19.61966 -19.51363  0.106033703
    ## SDiD -15.60383 -15.60540 -0.001570044

I ran out of iterations on both donor fits. How much did it matter? With
SC the estimate changed by about 0.106 packs per capita and with
synthetic DiD by less than 0.002. I used the same data and tuning
throughout. All that changed was how closely I solved the problem.

## Which standard error does the summary use?

We inspect the installed methods. The default `fast=FALSE` path calls
`vcov(object)`, whose first method is bootstrap. The fast path requests
the jackknife. Both return a missing value with one treated state. The
package explicitly declines to bootstrap this case. Deleting the sole
treated state in a jackknife leaves no treated observations.

``` r
summary_method <- getS3method("summary","synthdid_estimate")
vcov_method <- getS3method("vcov","synthdid_estimate")
print(formals(summary_method)$fast)
```

    ## [1] FALSE

``` r
print(body(summary_method)[[4]][["se"]])
```

    ## sqrt(if (fast) {
    ##     vcov(object, method = "jackknife")
    ## } else {
    ##     vcov(object)
    ## })

``` r
print(formals(vcov_method)$method)
```

    ## c("bootstrap", "jackknife", "placebo")

``` r
fit <- fits$SDiD
missing_se <- c(default=summary(fit)$se,fast=summary(fit,fast=TRUE)$se,
                ignored=summary(fit,se.method="placebo")$se,
                bootstrap=synthdid_se(fit,method="bootstrap"),
                jackknife=synthdid_se(fit,method="jackknife"))
stopifnot(all(is.na(missing_se)))
print(missing_se)
```

    ##   default      fast   ignored bootstrap jackknife
    ##        NA        NA        NA        NA        NA

The book attributes the default missing value to the jackknife. In this
revision the default uses the bootstrap. Passing `se.method` through the
summary's extra arguments does not change this call.

## Placebo standard error and assignment ranks

We reproduce the book's seed and the default 200 draws. Each draw
randomly orders the 38 donor states. The last becomes pseudo-treated and
the remaining 37 form its donor pool. California is absent. The refits
use the original tuning parameters and warm starts. We replay those
draws in five processes and compute the root mean square deviation from
the draw mean with divisor 200. We check it against both the direct
package call and the `did14b` cache. The column `within` gives the
largest range across draws treating the same state.

``` r
set.seed(12345)
direct <- as.numeric(synthdid_se(fit,method="placebo"))
replayed <- placebo_replay(fit)
print(replayed)
```

    ##         draws      distinct        within          mean            se
    ##  2.000000e+02  3.800000e+01  9.414691e-14  3.266341e-01  8.367993e+00
    ##         lower         upper
    ## -3.200509e+01  7.974386e-01

``` r
stopifnot(abs(direct-replayed["se"])<1e-9,
          abs(direct-cached("did14b")$se_placebo)<1e-9)
```

We get zero inside the normal interval. Why should the normal critical
value work in this sample? Knowing the spread of the placebos by itself
won’t tell us.

For a separate calculation suppose the policy has no effect in any state
in any year and the treated label is uniform conditional on the fixed
panel. We assign treatment once to each of the 39 states, keep the
adoption date fixed, and rerun the full tuning and fitting rule with all
other states as donors. We recompute the three paired differences within
each assignment. We rank absolute estimates and count all ties against
rejection. [Lean proves](../oracle-clt/ProfileInference/SynthRank.lean)
that the fraction of assignments with $p\leq\alpha$ is at most $\alpha$.

``` r
ranked <- assignment_test(Y,T0)
stopifnot(max(abs(ranked$table[1:3,"estimate"]-theta))<1e-10)
print(ranked$table)
```

    ##            estimate rank          p
    ## DiD      -27.349111    5 0.12820513
    ## SC       -19.619663    3 0.07692308
    ## SDiD     -15.603828    2 0.05128205
    ## SDiD_DiD  11.745283   14 0.35897436
    ## SC_DiD     7.729448   19 0.48717949
    ## SDiD_SC    4.015836   12 0.30769231

``` r
print(ranked$top)
```

    ##  Rhode Island    California West Virginia         Texas      Kentucky
    ##      32.11102      15.60383      15.15102      14.64600      14.55951

Only Rhode Island has a larger absolute synthetic DiD estimate. The
conditional two-sided rank probability is $2/39$. The rank for the
synthetic DiD minus ordinary DiD difference is $14/39$. The latter asks
about the difference under the same sharp null. It does not test
equality of the two estimators' expectations under arbitrary effects.
The tax increase was a state policy decision. The uniform assignment
assumption needs a separate justification.
