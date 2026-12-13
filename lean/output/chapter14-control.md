We rerun chunks `iv1`, `iv2` and `iv_cf` of `iv-rdd.qmd`. The book draws
10,000 observations on jointly normal, standardized $W,M,Z$ with
correlations $0.36$ for $(W,M)$, $0.64$ for $(W,Z)$ and zero for
$(M,Z)$. It sets $Y=W+M+U$ with an independent standard normal $U$. The
omitted variable is $M$.

### Which residual determines each standard error?

                 Estimate           SE
  ----------- ----------- ------------
  OLS           1.3589304   0.01396918
  adjusted      0.9924389   0.01086803
  TSLS          0.9724165   0.02312558
  manual        0.9724165   0.02953599
  augmented     0.9724165   0.02172998
  residual      0.6365784   0.02788706

The first five rows give treatment slopes, with fitted treatment in the
manual regression. The last gives the coefficient on the first-stage
residual. The test statistic is 22.827. We checked the two coefficient
formulas, all four standard errors in the last four rows against `lm`
and `sem` version 3.1.16.

Write centered treatment as $W=H+\hat V$. Let $e$ denote the augmented
residual. The structural residual is $e+\hat\rho\hat V$. The manual
second-stage residual is $e+(\hat\beta+\hat\rho)\hat V$. Orthogonality
implies that adding $c\hat V$ to $e$ increases the residual sum of
squares by $c^2\|\hat V\|^2$. The structural increase here is 2372.829.
All three variance estimates divide the residual mean square by
$\|H\|^2$. The two fits with a single slope use $n-2$ degrees of
freedom. The augmented regression uses $n-3$.

### How often do the intervals cover and the tests reject?

We check the nominal 95% treatment intervals under endogeneity and the
nominal 5% residual tests under exogeneity. For each sample we draw
independent standard normals $Z,V,U$ and put $W=0.64Z+\sqrt{0.5904}V$.
Here $V$ is the standardized first-stage shock. We use the same draws
for three outcomes $Y=W+\varepsilon$.

In the endogenous design we set
$\varepsilon=(25/41)\sqrt{0.5904}V+\sqrt{73/41}U$. This reproduces the
joint Gaussian law of $(Z,W,\varepsilon)$ in the book. We compare the
2SLS interval with the ordinary augmented interval. For the two null
designs we use $\varepsilon=U$ and $\varepsilon=ZVU$. Both errors have
zero conditional mean given $(W,Z)$. The second has conditional variance
$Z^2 V^2$.

We compare the ordinary residual test with HC0 using the same Student
critical value. For the weights $d=\hat V/\|\hat V\|^2-H/\|H\|^2$, the
HC0 variance is $\sum_i d_i^2e_i^2$. This is a check under the null. We
use 4,000 paired samples of 10,000 observations with five workers and a
separate seed for each block of 100 samples.

                                       Estimate     MCSE
  ---------------------------------- ---------- --------
  Coverage, 2SLS                         0.9558   0.0033
  Coverage, augmented                    0.9402   0.0037
  Rejection, constant variance           0.0482   0.0034
  Rejection, constant variance HC0       0.0480   0.0034
  Rejection, varying variance            0.2595   0.0069
  Rejection, varying variance HC0        0.0470   0.0033

The empirical standard deviation of the common treatment estimate was
0.02201. The mean 2SLS and augmented standard errors were 0.02211 and
0.02086. The difference in coverage was 1.55 percentage points.

For the second null, a useful diagnostic comes from replacing the
regression moments in $nd_i$ by their population values. This gives
$D=V/\sqrt{0.5904}-Z/0.64$. Independence, symmetry and the normal fourth
moment give $E[D^2 Z^2 V^2]=3E[D^2]$. The usual variance calculation
uses $E[D^2]E[\varepsilon^2]=E[D^2]$. A normal approximation with
variance three gives a two-sided rejection probability of 0.2578. The
simulation checks this approximation. The Lean Student law assumes
conditionally spherical Gaussian errors.

[Reproduction code](../code/iv_control.R) · [Lean
test](../oracle-clt/ProfileInference/ControlIVTest.lean)
