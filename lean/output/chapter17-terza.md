We check Equations 6--12b of `poisson-iv.qmd` at R book commit
`9068c14`. We ask how much the generalized residual changes the fitted
treatment coefficient. We first hold the panel design fixed and replace
counts by conditional means. We then restore the observed counts. Both
comparisons use the true and fitted probit indices.

### The mean given treatment

The book draws 500 independent units and observes each for five periods.
We run the original `demo-r` code through both regressions with seed
123. Independent standard normals $Z,X,V$ vary by unit and date. The
unit term is $C_i=0.6(\bar Z_i+\bar X_i)$ and $A_i=C_i+U_i$ with a fresh
standard normal $U_i$. We observe $D=1\{\eta+V\ge 0\}$ with
$\eta=0.8Z+0.5X+C_i$. The count is Poisson given the latent variables
with log intensity $a+0.2V$, where $a=0.5+0.8D+0.4X+A_i$.

Given the covariates, unit effect and treatment history, each $V$ has
its own truncated standard normal law. Write $s=2D-1$ and $r$ for the
loading on $V$. Completing the square gives

$$
k(D,\eta,r)=\log h=\frac{r^2}{2}+\log\Phi(s(\eta+r))-\log\Phi(s\eta).
$$

The mean is $\exp(a+k)$. We check the formula by integrating
$\exp(rv)\phi(v)$ over each treatment region for every pair of $\eta$ in
$\{-4,-1,0,1,4\}$ and $r$ in $\{-2,-0.2,0,0.2,2\}$. The largest absolute
log discrepancy across 50 integrals was 3.55e-15.

Joint normality is sufficient under the chapter's independence and mean
assumptions. To see why it is unnecessary, independently multiply each
intensity by either $1/2$ or $3/2$ with equal probability. The mean
multiplier is one and its second moment is $5/4$. The added log error
has two distinct atoms, which rules out joint normality of the new
outcome error and $V$. At $r=0$ the mixed count has mean $\exp(a)$ and
variance $\exp(a)+\exp(2a)/4$. We can use the mean for Poisson
pseudo-maximum likelihood without assuming the observed count has a
Poisson distribution.

### How much does the approximation change the fit?

We estimate a probit with $Z,X$, their unit means and time effects on
all 2,500 rows. We absorb unit and time effects in the outcome fit. All
units contribute when we use conditional means. With observed counts, 13
units have zero totals and leave the slope objective unchanged. The
exact fit uses $k$. The linear fit uses $r s\phi(s\eta)/\Phi(s\eta)$
with a freely estimated $r$. We label the two coefficients on $D$ by
their adjustment.

                     Exact D   Linear D    Exact r   Linear r
  --------------- ---------- ---------- ---------- ----------
  Mean, true        0.800000   0.807963   0.200000   0.195105
  Mean, fitted      0.796857   0.803850   0.200284   0.196177
  Count, true       0.694246   0.712951   0.258381   0.246187
  Count, fitted     0.689223   0.705107   0.259429   0.249516

We put in 0.8 and got back 0.69425 even using the exact offset and the
true index on this panel. So we can’t blame the whole difference on the
approximation. Keeping the true index and using conditional means we get
an increase in the treatment slope of 0.00796 from approximating. With
the actual counts and the index we fitted we get an increase of 0.01588.

At $r=0.2$ the log remainder at a common index is bounded by 0.02.
Changing the index can add up to $0.2|\hat\eta-\eta|$ observation by
observation. We report the largest absolute errors over all rows. The
second entry changes only the index. The third uses the fitted index and
the linear approximation together. The fourth is the largest combined
upper bound.

    ## linearization         index      combined         bound
    ##     0.0199986     0.0473466     0.0438930     0.1015888

### Does the design identify the loading?

Let $U$ span unit indicators, time indicators, treatment and $X$. We
project the generalized residual off $U$ and normalize the remainder $w$
to have $\sum_j |w_j|=1$. We check that $w$ annihilates each column. We
evaluate $w^\top k'(r)$ on 401 equally spaced points from $-2$ to $2$.
Each derivative is 1-Lipschitz, so we subtract the covering radius 0.005
from the smallest value. A positive margin separates distinct loadings
after adjustment for $U$. This concerns the conditional means at the
specified index. It does not imply a unique sample optimum.

    ##                    balance min_slope    margin
    ## Mean, true    4.556360e-17 0.3257284 0.3207284
    ## Mean, fitted  3.918713e-17 0.3271884 0.3221884
    ## Count, true   6.540450e-17 0.3262190 0.3212190
    ## Count, fitted 8.939247e-17 0.3274944 0.3224944

### Searching the full interval

At fixed $r$ we fit six common slopes by Newton iteration. Within each
unit let $p_j$ be the normalized exponential of the common index plus
the offset. The loss is $-\sum_j y_j\log p_j$. Profiling out the unit
intercepts removes the constant $\sum_i T_i(1-\log T_i)$ from the
original count loss, where $T_i$ is the unit count total. We find a
candidate by solving the outer score equation.

For the observed counts and estimated index we also bound every cell in
$[-2,2]$. At each center $c$ we adjust the fitted means by a weighted
linear projection. Write $m$ for the positive adjusted vector and
$u=m-y$. The target condition is $u\perp U$. For a cell of radius $b$
the lower bound, with the same constant removed, is

$$
-\sum_j m_j\log(m_j/T_{i(j)})+u^\top k(c)
-b|u^\top k'(c)|-\frac{b^2}{2}\sum_j (y_j-m_j)_+ .
$$

We bisect cells whose bound is within $10^{-8}$ of the candidate loss or
lower. After 22 levels we check that the final partition covers the
interval without gaps. The retained endpoints enclose the competitive
cells. The gap is candidate loss minus the smallest lower bound. We also
report the largest absolute score imbalance and center loss discrepancy
on the final partition.

    ##           cells        retained            left           right             gap
    ## 5.800000000e+01 6.000000000e+00 2.594242096e-01 2.594356537e-01 9.604264051e-10
    ##     max_balance max_duality_gap
    ## 5.524469771e-13 3.637978807e-12

Lean proves the bound for exact balance and real arithmetic. These
calculations use floating point. The endpoints are numerical evidence.
We independently optimize the `fixest::fepois` profile and compare the
loading. At the same loading we compare the common slopes and fitted
counts, then remove the common $r^2/2$ term. We check the naive and
linear slopes against the book fits and the loss difference against the
log likelihood difference. The entries are absolute discrepancies.

    ##        rho     slopes     fitted   constant      naive     linear difference
    ##  1.372e-08  7.808e-11  5.463e-09  1.847e-13  5.551e-16  2.933e-10  3.638e-12

### Sampling variation

We used seeds 1001 through 1499 to get the same 499 bootstrap samples of
units as in the book. If we drew somebody twice we gave the two copies
different IDs. Each time we fitted the probit again, solved the exact
profile score and ran the generalized residual regression in the book
again. We report the standard deviations over these paired draws. In the
last column we took the difference first.

               Exact     Linear   Difference
  ------- ---------- ---------- ------------
  alpha     0.058574   0.055287     0.009134
  rho       0.040905   0.038968     0.006362

When we say exact, how much did we check? Only for the original counts
at the estimated index did we check the whole interval. Elsewhere we
used roots of the score. With just one simulated panel and its resamples
we can’t say how often we cover or which estimator generally does
better.