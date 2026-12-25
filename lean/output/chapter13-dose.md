We examine Equations 1--7 in `did-continuous.qmd` at R book commit
`9068c14`. We ask whether the same observed distribution can support
different causal responses. We first work in the population. We then
study an estimator that compares a shrinking interval around a positive
dose with the untreated group.

## Population and intervention

Half the population receives dose zero. Among treated units the chosen
dose $G$ is uniform on $[1,2]$. We use $g$ for the dose a group chooses
and $d$ for the intervention we apply to that group. Set $$
F_{a,b}(d,g)=d+a d(g-d)+b d(g-d)
\left\{\frac{1}{12}+(d-1.5)(g-1.5)\right\}.
$$ In the [Lean
example](../oracle-clt/ProfileInference/DosePolynomial.lean), the first
outcome is zero and the second potential outcome is $F_{a,b}(d,g)$. All
models have zero untreated change. The observed change is
$F_{a,b}(g,g)=g$ for every unit. Even the full joint distribution of
dose and the two observed outcomes is the same across models.

For fixed $d$, $E[G-d\mid G>0]=1.5-d$ and
$E[(G-d)(G-1.5)\mid G>0]=1/12$. The two contributions multiplied by $b$
cancel in the mean. It follows that $$
ATE(d)=d+a d(1.5-d),\qquad ATE'(d)=1+a(1.5-2d).
$$ The left panel compares two population curves. With $a=0$ the slope
is one. With $a=1$ the slope is minus one at $d=1.75$. Both satisfy
ordinary parallel trends.

The right panel fixes $a=0$, so that strong parallel trends also hold.
It compares responses within the group choosing 1.5. Its slope at 1.5 is
$1-b/8$. We can set that slope to any $r$ by choosing $b=8(1-r)$. The
population slope remains one. [Lean proves both
statements](../oracle-clt/ProfileInference/DoseSelection.lean) using a
uniform dose law with an untreated atom.

``` r
source("../code/dose_identification.R")
print(R.version.string)
```

    ## [1] "R version 4.6.2 (2026-10-29)"

``` r
print(check_doses())
```

    ##     baseline     diagonal   population          avg        fixed
    ## 0.000000e+00 0.000000e+00 4.440892e-16 0.000000e+00 4.440892e-16

``` r
dir.create("../saved_figs",showWarnings=FALSE)
dose_figure("../saved_figs/chapter13-dose.png")
```

![Left, two population curves under ordinary trends. Right, two
fixed-group curves under both restrictions. All four models yield the
same observations.](../saved_figs/chapter13-dose.png)

How accurate should we expect the numerical calculation to be? We only
have a quadratic to integrate in the group variable so two Gaussian
quadrature points suffice. In the intervention variable the polynomials
are such that taking symmetric differences gives us the derivative
exactly too. Of course we can still have rounding error on the computer.
We give the largest differences for 12 pairs of parameter values. In the
[Lean integral](../oracle-clt/ProfileInference/DoseUniform.lean) we use
the probability measure itself.

## Why a single dose needs care

Take $d_0=1.75$ and replace the entire surface above by
$F(d,g)=c\,1\{d=d_0\}$. Ordinary and strong trends hold at every group.
Changing $c$ changes the mean effect at $d_0$ and leaves the observed
law fixed because $P(G=d_0)=0$. [Lean proves this for every massless
positive dose](../oracle-clt/ProfileInference/DoseSpike.lean). The next
calculation contrasts an intervention on the whole treated population
with assigning each unit its chosen dose.

``` r
spike <- function(d,c) c*(d==1.75)
print(sapply(c(-2,0,5),function(c) {
  left <- integrate(function(g) spike(g,c),1,1.75)
  right <- integrate(function(g) spike(g,c),1.75,2)
  c(observed=left$value+right$value,intervention=spike(1.75,c))
}))
```

    ##              [,1] [,2] [,3]
    ## observed        0    0    0
    ## intervention   -2    0    5

We split the integral at the exceptional dose. It has zero probability.
In the proof we only need equality almost everywhere, however we
integrate numerically.

## A shrinking dose interval

We compare the mean change for units with $|G-1.75|<h$ and $G>0$ with
the mean change for untreated units. For $0<h<0.25$ the probability of
the interval is $h$. Its population comparison is exactly 1.75 because
the dose density is constant and the observed mean change is linear on
this interval.

For the simulation we generate independent units from the same dose law.
We add a standard normal baseline $Y_1$, a common trend of 0.3 and an
independent standard normal shock $U$. Thus
$Y_2(d)=Y_1+0.3+U+F_{a,b}(d,G)$. Every replication uses identical draws
across the three models and both radii. The code checks equality of all
observed outcomes. We use 2,000 replications with seeds 63001 through
65000 and four processes. Samples at smaller sizes are prefixes of the
largest sample.

With $h=n^{-1/3}$ the expected count is $n^{2/3}$. With $h=1/n$ the
expected count is one. We report the frequency of empty intervals for
the second choice. In the first choice `ownRMSE` uses the own-dose
effect 1.75. The column `altRMSE` compares the same estimate with the
treated population effect 1.3125 under $a=1$.

``` r
tab <- simulate_dose()
print(round(tab[,1:6],4))
```

    ##          n  expected     count   mean ownRMSE altRMSE
    ## [1,]   500   62.9961   62.9155 1.7497  0.1404  0.4592
    ## [2,]  2000  158.7401  158.4935 1.7481  0.0873  0.4443
    ## [3,]  8000  400.0000  399.5355 1.7518  0.0524  0.4424
    ## [4,] 32000 1007.9368 1008.2085 1.7502  0.0323  0.4389

``` r
print(round(tab[,c("n","narrowCount","empty","theory")],4))
```

    ##          n narrowCount  empty theory
    ## [1,]   500      1.0215 0.3605 0.3675
    ## [2,]  2000      1.0135 0.3610 0.3678
    ## [3,]  8000      0.9665 0.3845 0.3679
    ## [4,] 32000      0.9855 0.3785 0.3679

The first radius gives an increasingly precise estimate of the own-dose
effect. Under $a=1$ the error relative to the treated population effect
approaches 0.4375. Under the second radius, the probability of no
observations is $(1-1/n)^n$, which tends to $e^{-1}$. A ratio with an
empty denominator carries no information about the local mean. The [Lean
consistency theorem](../oracle-clt/ProfileInference/DoseEstimator.lean)
requires a diverging expected count, a shrinking radius, a finite second
moment and a local bound on the conditional second moment of the change.
It concerns a fixed target dose. It does not supply simultaneous
confidence bands.
