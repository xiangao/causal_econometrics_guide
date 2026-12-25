We compare two instruments for the effect of eligibility. We also ask
why adjusting for expected eligibility changes the estimate within a
draw. We rerun `ri-mc` in `recentered-instruments.qmd` at R book commit
`9068c14`. We check its inputs and results against the HTML cache, then
recover the coefficients, clustered standard errors and first stages
from sums.

### What varies across draws?

We hold the 10,000 people, their states, incomes and errors fixed. In
Equation 6, each of 50 states draws a threshold independently and
uniformly from $0.5,1,1.38,2$. We use the 1,000 stored assignments. For
income $v_i$ and state $s(i)$,

$$
x_i(t)=1[v_i<t],\quad X_i=x_i(T_{s(i)}),\quad Y_i=0.3X_i+u_i.
$$

The fixed errors contain $-0.5\log v_i$, a state effect and individual
noise. Write $\mu_i$ for the mean of $x_i(t)$ over thresholds and $f(t)$
for its mean over people. The first is expected eligibility at a given
income. The second is national eligibility at a given threshold.

### Which people identify the effect?

For a formula $z_i(t)$ let $w_i$ be its covariance with $x_i(t)$ over
the four thresholds. With fixed individual slopes the ratio of the
expected moments weights slopes in proportion to $w_i$. We group the
normalized weights by expected eligibility. The last two columns each
sum to one.

  mu          n   National   Recentered
  ------ ------ ---------- ------------
  0        2730    0.00000      0.00000
  0.25     2307    0.30626      0.30733
  0.5      2042    0.35662      0.36270
  0.75     2477    0.33712      0.32997
  1         444    0.00000      0.00000

The 3,174 people whose status never changes contribute zero weight. With
recentered eligibility, $w_i=\mu_i(1-\mu_i)$. With national generosity,
the average weight equals the variance of $f(t)$. The two averages
differ by the mean square of $x_i(t)-\mu_i-f(t)+\bar f$ over people and
thresholds. This measures the within-state variation that a common
instrument misses.

### Do the regressions agree with the moments?

We demean $X$, $f(T)$ and $X-\mu$ for the first three columns of the
instrument matrix. For the fourth, we remove the intercept and $\mu$
from $X$. For each column $z$ the slope is $z'Y/(z'X)$. We remove the
same controls from $Y-\hat bX$ to get $r$. With $S=50$, $n=10000$ and
$k$ fitted coefficients, the squared standard error is

$$
\frac{S}{S-1}\frac{n-1}{n-k}
\frac{\sum_s(\sum_{i\in s}z_i r_i)^2}{(z'X)^2}.
$$

We use $k=3$ with the extra control and $k=2$ otherwise. We use the
book's multiplier 1.96. The first-stage column reports the mean squared
sample correlation for each excluded instrument.

                    mean        sd   coverage        R2
  ------------ --------- --------- ---------- ---------
  OLS            0.63681   0.04871      0.000        NA
  National       0.30219   0.16659      0.937   0.26289
  Recentered     0.30012   0.08585      0.927   0.58940
  Controlled     0.30040   0.07964      0.935        NA

    ## Maximum absolute differences from fixest 0.14.2

    ##       est        se        r2
    ## 1.237e-12 3.144e-13 4.441e-16

Let $m$ denote centered $\mu$ and $a=m'X/(m'm)$. Write $d$ for centered
$X-\mu$ and $h$ for $X$ residualized on the intercept and $\mu$. Since
$d=h+(a-1)m$, the recentered IV slope and controlled OLS slope obey

$$
\hat b_R-\hat b_C=(a-1)\frac{m'(Y-\hat b_C X)}{d'X}.
$$

I checked this in every draw. Notice that I haven’t subtracted the
fitted control yet when I calculate the residual in the second factor.

    ##                    Min.  1st Qu.   Median     Mean  3rd Qu.    Max.
    ## a            7.5344e-01 0.957370 0.997656 0.999122 1.042060 1.19907
    ## absolute_gap 1.5345e-05 0.010953 0.023625 0.028227 0.039135 0.15802

    ## Maximum absolute discrepancy 2.498002e-16

### How much uncertainty comes from the state draws?

Use design-centered $z_i(t)$, either $f(t)-\bar f$ or $x_i(t)-\mu_i$.
Let $u_i^*$ be the residual from projecting the fixed error on the
intercept and any included control. The null score is the sum of
$H_s(T_s)=\sum_{i\in s}z_i(T_s)u_i^*$. These state terms have mean zero
and are independent. Thus the score variance is $\sum_s E[H_s^2]$.

Write $Z_s(t)$ and $X_s(t)$ for the state totals of $z_i(t)$ and
$x_i(t)$. Demeaning within a draw gives the expected first-stage cross
product

$$
E[D]=\sum_i E[z_i X_i]-\frac1n\sum_s E[Z_s X_s].
$$

For controlled OLS, subtract $\sum_s E[(\sum_{i\in s}m_i z_i)^2]/(m'm)$
as well. Each expectation uses four values. We check the state sums
against the individual regressions for all draws. We report the expected
denominator and exact null score standard deviation beside their Monte
Carlo counterparts.

                  signal      stage   draw_stage    score_sd   draw_score_sd
  ------------ --------- ---------- ------------ ----------- ---------------
  National       0.06347    622.007     620.1923    99.48024        101.9043
  Recentered     0.14075   1394.718    1391.7516   117.05870        119.0661
  Controlled     0.14075   1391.019    1388.9101   108.19888        110.5394

                 linear_sd   draw_sd
  ------------ ----------- ---------
  National         0.15993   0.16659
  Recentered       0.08393   0.08585
  Controlled       0.07778   0.07964

Here signal is the average $w_i$ before sample adjustment. The linear
approximation divides the score standard deviation by $E[D]$. The
measured slope spread uses a different denominator in every draw. The
national instrument has the smaller score standard deviation and less
than half the expected first-stage cross product of recentered
eligibility. Its slope varies almost twice as much. These results
describe this population and policy design. The clustered interval
coverages are simulation frequencies.
