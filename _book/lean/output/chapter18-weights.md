We check Equation 2 and the R chunks `dgp`, `iptw`, `msm` and
`msm-history-contrast` in `g-methods.qmd` at book commit `9068c14`. We
ask how much of the change after capping persists in the population. We
also compare the uncertainty calculated with fixed weights to the
variation when we estimate them again.

### The treatment histories

We draw independent standard normals $X,V,E$ and fresh uniforms for the
two treatment decisions. Write $X=L_0$, $A=A_0$, $M=L_1$, $B=A_1$ and
$p(x)=\operatorname{logit}^{-1}(-0.5+0.8x)$. We generate

$$
A\sim\mathrm{Bernoulli}(p(X)),\quad M=X/2+A+V,\quad
B\sim\mathrm{Bernoulli}(p(M)),\quad Y=(A+B+M+X)/2+E.
$$

Under history $h=(a,b)$, the conditional outcome mean given the shocks
$X,V$ is $y_h=a+b/2+3X/4+V/2$. The always-versus-never contrast is 1.5.
The additive model is correct for these four regime means.

Let $e_h$ be the probability of $a$ at $X$ times the probability of $b$
at $X/2+a+V$. Let $q_h=E[e_h]$. The numerator model has a separate
second-treatment probability at each first treatment. Its fitted product
equals the history share at an interior maximum. With true
probabilities, the stabilized weight in cell $h$ is $q_h/e_h$. Dividing
the weighted outcome total by the weight total cancels $q_h$ within that
cell.

### Population calculation

To get the distribution of the weights we have to allow for how often we
would see each history. We solve

$$
\sum_h E[e_h\,1\{q_h/e_h>c\}]=0.01.
$$

Here the shocks have continuous positive densities and the conditional
probability varies strictly with $V$. We get a continuous weight
distribution with positive mass on both sides of the cutoff in every
neighborhood. For $R_h=\min(1,c e_h/q_h)$ the capped mass and mean are

$$
w_h=q_h E[R_h],\qquad m_h=E[R_h y_h]/E[R_h].
$$

We integrate over the two normal shocks. Conditional on $X$, we split
the inner integral at the value of $V$ where the cap starts to bind. On
the uncapped part we use the normal tail probability and first moment.
For the rest we use Gauss--Legendre quadrature on intervals within ten
standard deviations. We split the outer integral where the
first-treatment probability crosses $q_h/c$.

    order    cutoff      early        late   additive     direct           gap
  ------- --------- ---------- ----------- ---------- ---------- -------------
       32   3.60727   1.044034   0.5506762    1.59471   1.597503   -0.00279322
       48   3.60727   1.044034   0.5506762    1.59471   1.597503   -0.00279322
       64   3.60727   1.044034   0.5506762    1.59471   1.597503   -0.00279322

                 q   truth        tail        mass         mean
  ---- ----------- ------- ----------- ----------- ------------
  00     0.3817378     0.0   0.0036190   0.3760350   -0.0317274
  10     0.1569860     1.0   0.0009685   0.1560188    0.9978218
  01     0.2262112     0.5   0.0012057   0.2249827    0.5076021
  11     0.2350651     1.5   0.0042068   0.2268528    1.5657760

The largest change from order 48 to 64 was 4.13e-14. This checks
numerical stability. We have no certified quadrature error bound. The
table gives each history's observed probability, intervention mean,
joint probability of that history and a binding cap, capped mass and
capped mean. We use `direct` for the unrestricted difference of cell
means. It includes the pathway through $M$.

We get an increase of 0.06578 for always treating and a decrease of
0.03173 for never treating. Taking the difference before rounding we get
an increase of 0.09750 with no restrictions. Now run weighted least
squares on the four means imposing additivity. We lose 0.00279 so we are
left with an increase of 0.09471 in the population. How much of this do
we know from the proof? In Lean we get the sign for the unrestricted
comparison at any finite positive cutoff. We calculated the adjustment
for additivity numerically at the population percentile.

### The book sample

We rerun the chunks and compare the data, both sets of weights, six
coefficient vectors and the two survey covariance matrices to the three
saved caches. The largest numerical discrepancy is 0.00e+00. We
separately fit the denominator logits by Newton iteration and use
observed history shares in the numerator. The largest absolute
difference in weights is 8.43e-07. For the slopes, contrasts, gap and
standard error it is 2.63e-08. The cutoff is 3.417375. The row `raw`
below uses uncapped stabilized weights.

  ----------------------------------------------------------------------------------
             early       late   additive     direct        gap         se      share
  ----- ---------- ---------- ---------- ---------- ---------- ---------- ----------
  raw     1.063822   0.496215   1.560037   1.553029   0.007009   0.071506   0.531757

  cap     1.107789   0.544678   1.652466   1.645539   0.006927   0.057838   0.242813
  ----------------------------------------------------------------------------------

Let $D_i=(1,A_i,B_i)'$, $l=(0,1,1)'$ and $r_i$ be the fitted residual.
With weights held fixed, the survey variance of the sum of slopes is

$$
\frac{n}{n-1}\sum_i
\left[w_i r_i D_i'\left(\sum_j w_j D_j D_j'\right)^{-1}l\right]^2.
$$

The column `share` gives the fraction of this sum from the same 50 rows
in both fits. It falls from 53.2% to 24.3%. A large weight alone does
not determine this contribution.

### Resampling the book sample

Suppose we drew the same person twice. Should we give that person the
weight we got in the original sample? We did it both ways. We drew 5,000
rows with replacement 999 times with seeds 181001 through 181999. First
we ran both denominator logits again and got both numerator
probabilities from the new history shares. We also calculated the type 7
sample quantile again. Then on exactly the same rows we used the old
weights and cutoff. We give the paired change in the additive fit and
the new cutoff in the last two rows.

                 average        SD      2.5%     97.5%
  ------------ --------- --------- --------- ---------
  raw            1.55973   0.05759   1.45071   1.67126
  cap            1.65369   0.04821   1.55969   1.74983
  frozen_raw     1.55787   0.06797   1.42025   1.68918
  frozen_cap     1.65215   0.05577   1.54686   1.76492
  shift          0.09396   0.02798   0.04826   0.15315
  cut            3.39946   0.16143   3.10458   3.72272

Even refitting we miss 1.5 with the percentile interval for the capped
estimate. We have allowed for having to estimate the first stage but we
are still changing the population quantity by capping. We have the
quantiles for this bootstrap distribution. We haven’t proved coverage.

### Repeated samples

This time we drew 1,000 independent samples from the same model with
5,000 rows each, using seeds 182001 through 183000. We estimated the
weights and the cutoff each time. For the additive models we also tried
going out 1.96 survey standard errors on either side treating the
weights as fixed.

              target   average        SD      MCSE
  -------- --------- --------- --------- ---------
  raw        1.50000   1.50069   0.06530   0.00206
  cap        1.59471   1.59591   0.04956   0.00157
  direct     1.59750   1.59923   0.05113   0.00162
  cut        3.60727   3.61062   0.18569   0.00587

               mean_SE     own   causal     RMSE
  ---------- --------- ------- -------- --------
  uncapped      0.0750   0.981    0.981   0.0653
  capped        0.0595   0.978    0.664   0.1079

Here `own` measures coverage of each estimator's population target. We
calculate `causal` and RMSE against 1.5 for both fits. The Monte Carlo
standard error of any reported coverage fraction is at most 0.016.
Capping reduces sampling variation while increasing the root mean
squared error for the causal contrast in this design.

We used four workers with one BLAS thread each. We took the sample fits
from the R book and added the population calculation, variance shares,
paired bootstrap and repeated samples. In Lean we assume the fitted
coefficients and the empirical averages we need converge along the path.
We still need to know how the numerical logit solver behaves and what
distribution we get for the fitted difference over samples.