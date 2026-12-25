We check the `dgp`, `ltmle` and `ltmle-contrast` chunks of
`g-methods.qmd` at R book commit `9068c14`. We want to know how the
package estimates uncertainty when it fits both regimens on the same
people. We also check what changes when we bound the cumulative
probabilities used for targeting.

### The design

We draw $X,V,E$ independently from the standard normal law. Write
$X=L_0$, $A=A_0$, $M=L_1$ and $B=A_1$. We use independent uniforms for
the two assignments with $p(x)=\operatorname{logit}^{-1}(-0.5+0.8x)$.

$$
\begin{aligned}
A&\sim\mathrm{Bernoulli}(p(X)), &M&=X/2+A+V,\\
B&\sim\mathrm{Bernoulli}(p(M)), &Y&=(X+A+M+B)/2+E.
\end{aligned}
$$

Setting $A=B=a$ gives $Y(a,a)=1.5a+0.75X+0.5V+E$. The contrast is 1.5.
We know the shocks here and can recover them from the observed data when
checking the oracle calculation.

### Reconstructing the package fit

We used `ltmle` version 1.3.0. We reran both calls and checked the data,
probabilities, predictions, parameters and influence rows against the
caches. The largest absolute discrepancy in the numerical comparisons
was 0.00e+00. The single-regimen estimate was 1.510559.

We inspected `CalcCumG`, `Estimate`, `UpdateQ`, `CalcIC`, `FinalizeIC`,
`NormalizeIC` and `summary.ltmleEffectMeasures`. Both treatment models
use logistic regression. The first conditions on $X$ and the second on
$X,A,M$. For regimen $a$ we use the fitted probability of $A=a$ and the
product of that probability with the fitted probability of $B=a$ at
$A=a$. We bound each cumulative probability below by 0.01. Call the
results $p_a,g_a$.

The outcome is rescaled by subtracting its sample minimum and dividing
by its sample range. We fit a fractional logistic regression on
$X,A,M,B$. At each regimen we predict at $A=B=a$ with the observed $M$.
We fit a logistic intercept update with this prediction's logit as
offset, using adherent rows weighted by $1/g_a$. We regress the updated
prediction on $X,A$ using all rows, predict at $A=a$ and repeat the
update among rows with $A=a$ using $1/p_a$. The stacked intercept and
treatment indicator allow separate intercept updates for the two
regimens.

Write $Q_a$ for the first updated prediction in this backward recursion
and $B_a$ for the second. Returning to the original units gives

$$
D_a=B_a-\bar B_a+
\frac{1\{A=a\}}{p_a}(Q_a-B_a)+
\frac{1\{A=B=a\}}{g_a}(Y-Q_a).
$$

We plugged in the package coefficients and averaged each term over the
sample to get the three columns below.

           base        first        last
  -------- ----------- ------------ ------------
  always   4.896e-16   1.066e-11    3.808e-11
  never    1.981e-16   -2.341e-15   -1.316e-14

The package stores influence rows $(u,v)$ for two logit coefficients. If
the scaled mean in arm $a$ is $m_a$, put $d_a=m_a(1-m_a)$ and let $R$ be
the sample range of $Y$. We recover $D_0=R d_0 u$ and $D_1=R d_1(u+v)$.
The largest absolute discrepancy with the residual calculation is
3.74e-12. The package uses the influence covariance for this continuous
outcome.

                     mean         SE       lower      upper
  ----------- ----------- ---------- ----------- ----------
  treatment      1.510559   0.039810    1.432533   1.588585
  control       -0.026342   0.030169   -0.085472   0.032788
  ATE            1.536901   0.047618    1.443572   1.630230

               always      never
  -------- ---------- ----------
  always     7.924146   0.568855
  never      0.568855   4.550770

                 base      first        last
  ------- ----------- ---------- -----------
  base       0.002153   0.000817   -0.002097
  first      0.000817   1.166230    0.101230
  last      -0.002097   0.101230    9.968924

The first covariance matrix concerns the arm rows. The second splits
their difference into baseline, intermediate and final terms. Dividing
the sample standard deviation of $D_1-D_0$ by $\sqrt n$ gives 0.0476177.
Adding the two arm variances and ignoring their covariance gives
0.0499498.

The control-mean test of zero in the original units gives a two-sided
$p$-value of 0.3826. The package computes the arm test before restoring
the original location. Its zero corresponds here to the sample minimum,
-5.347784. The shift cancels in the difference.

### Independent calculation

We used separate Newton solves for both treatment logits, the fractional
logistic regressions and each fluctuation. The code uses all rows for
estimation and evaluation. We compared the results to the package in the
book sample, in that sample with a 0.05 floor, and in the first six
replications below where the default floor affected a targeting weight.
We counted affected visit and person pairs. Every other column gives a
maximum absolute discrepancy, except `score` which gives the largest
absolute targeting residual average from our solver.

  ---------------------------------------------------------------------------------------------------------
            hit   mean      row       SE        CI        iptw      first     joint     Qstar     score
  --------- ----- --------- --------- --------- --------- --------- --------- --------- --------- ---------
  book      0     2.9e-10   2.7e-06   1.0e-09   2.4e-09   2.6e-08   6.8e-09   8.3e-09   2.5e-10   7.0e-13

  higher    6     5.8e-10   2.7e-06   8.1e-10   2.5e-09   2.0e-08   6.8e-09   8.3e-09   2.1e-10   7.1e-13

  draw11    1     1.3e-10   1.6e-07   2.5e-11   1.9e-10   5.2e-10   8.9e-16   3.2e-10   1.5e-10   1.9e-12

  draw21    1     7.0e-10   1.0e-06   2.6e-10   1.2e-09   8.1e-09   1.8e-15   3.2e-09   6.7e-11   4.8e-13

  draw30    1     1.6e-10   5.6e-07   2.1e-10   6.5e-10   5.0e-09   1.8e-09   1.8e-09   1.9e-10   1.4e-12

  draw46    1     2.7e-10   5.6e-07   1.9e-10   5.5e-10   4.3e-09   1.5e-09   1.5e-09   7.5e-11   4.3e-13

  draw88    1     3.5e-10   1.4e-06   4.4e-10   1.5e-09   9.9e-09   1.6e-09   3.5e-09   3.3e-11   4.2e-13

  draw111   1     3.5e-10   9.0e-07   2.9e-10   9.0e-10   6.6e-09   2.4e-09   2.4e-09   2.6e-10   2.9e-13
  ---------------------------------------------------------------------------------------------------------

Did we ever use the lower bound in the book example? We found 47 of the
10,000 predicted final cumulative probabilities for the two regimens
below 0.01. But in none of these cases did the person follow the regimen
in question. We tried 0.05. Now we got the positivity warning and an
estimate of 1.545541. We got 1.553029 with the IPTW option and 1.547883
with g-computation. Notice the agreement with the unrestricted estimate
before capping in the weighting report. With IPTW the package takes the
difference between two normalized means.

### Population variance

For the benchmark we use the true probabilities without a lower bound.
With $p_a=P(A=a\mid X)$ and $g_a=p_a P(B=a\mid A=a,X,M)$ evaluated at
$M=X/2+a+V$, the baseline term $0.75X$ cancels between regimens. The
remaining increments are orthogonal. Their variances add.

$$
\mathcal V=\sum_{a=0}^1\left\{\tfrac14 E[1/p_a]+E[1/g_a]\right\}.
$$

We integrate using $E[\exp(tX+uV)]=\exp((t^2+u^2)/2)$. The first two
columns are the inverse probability expectations. The last includes
baseline variation for one arm.

               first       last   variance
  -------- --------- ---------- ----------
  always     3.27050   7.831284   9.211409
  never      1.83527   3.780918   4.802236

The arm covariance is $0.75^2$. The contrast variance per row is
12.888645 and the benchmark standard error is 0.0507713. Lean proves
that this variance is the supremum of information ratios over bounded
mean-zero density perturbations. The corresponding fitted interval
theorem assumes empirical cancellation, product rates and sufficiently
accurate targeting. A fixed positive probability floor violates one of
those assumptions in this design.

### Repeated samples

We used seeds 183001 through 184000 to get 1,000 samples of 5,000
people. Take one sample. We know the truth so we can add the average
oracle influence to it. On the same people we fit the model three times,
once with no lower bound, once with the package default of 0.01 and once
with 0.05. We used the independent solver after doing the comparisons
above. To get each interval we went out the 97.5th percentile of the
standard normal times the paired standard error on either side.

  ---------------------------------------------------------------------------------
                   mean        sd    meanSE   cover   anyBound   meanHits    rmsGap
  ----------- --------- --------- --------- ------- ---------- ---------- ---------
  oracle        1.49889   0.05117   0.05042   0.945      0.000      0.000   0.00000

  unbounded     1.49878   0.05085   0.05033   0.942      0.000      0.000   0.00394

  book          1.49875   0.05046   0.05006   0.942      0.081      0.084   0.00497

  higher        1.49769   0.04887   0.04728   0.937      1.000     12.112   0.01228
  ---------------------------------------------------------------------------------

How often did the bound change even one weight in the targeting step? We
give this fraction, the mean number changed and the root mean square
difference from the oracle estimate in the last three columns. With the
default we found 81 such samples. We got 94.2% coverage whether we
imposed this bound or left it off. The Monte Carlo standard error is
about 0.7 percentage points here. We have only tried one sample size. We
can’t tell what happens in the limit if we keep the same bound.

We used four workers with one BLAS thread each. You can find the two
package fits in the R book. We added the independent solver, the
variance calculation for comparison, the changes in the bound and the
repeated samples here.