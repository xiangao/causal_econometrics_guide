We reproduce `ri-adh`, `ri-adh-perm` and `ri-deworm` in
`recentered-instruments.qmd` at R book commit `9068c14`. We compare the
three chunks with their HTML caches. We then reconstruct the fits from
weighted residuals and check the randomization calculations
independently.

### What must the controls absorb?

We hold the 1,444 zone-period observations, population weights and
133,936 share entries fixed. Each period has 397 shocks. We use either
two period blocks or 40 sector-period blocks. Conditional on the
multiset of shocks in each block, uniform permutation gives each
industry its block mean in expectation. Multiplication by the share
matrix gives the expected instrument $\mu$. We check that every saved
column permutes all 794 positions and stays inside the stated blocks.

Let $z$, $x$ and $y$ be the residuals of the instrument, US exposure and
change in the manufacturing employment share after scaling each variable
and control by the square root of the weight. We recover $z'y/(z'x)$ and
the clustered standard error from the 48 state sums of
$z_i(y_i-\hat b x_i)$. With $n$ rows, $G$ states and $k$ coefficients
including division effects, the variance correction is
$G(n-1)/[(G-1)(n-k)]$.

                               b         se
  ------------------ ----------- ----------
  ADH                  -0.596360   0.100377
  Omit share           -0.711711   0.083493
  Period               -0.266679   0.087177
  Sector by period     -0.143559   0.116861

    ## Maximum discrepancies from fixest 0.14.2

    ##         b        se
    ## 7.966e-15 2.207e-15

Each of the first two columns below gives the fraction of the weighted
residual sum of squares of the corresponding $\mu$ left after adding the
indicated controls to the base regression. The last column is the IV
slope. We add the shared slope on the constructed manufacturing share
and the union of both designs' controls as sensitivity checks.

                          period     sector       slope
  ------------------- ---------- ---------- -----------
  Base                  1.000000   1.000000   -0.711711
  ADH                   0.529876   0.646421   -0.596360
  Shared slope on S     0.436118   0.589684   -0.488605
  Period                0.000000   0.298082   -0.266679
  Sector by period      0.298389   0.000000   -0.143559
  Both                  0.000000   0.000000   -0.132162

The sector blocks refine the period blocks. The two regression
specifications do not nest. The period regression includes $S$ and its
interaction with period. The sector regression adds one column, the
sector design's expected instrument. A nonzero fraction means some fixed
error vector can give a nonzero expected score. It does not establish
bias for the actual error.

### Where does the test change its decision?

Under the sharp null the adjusted response $Y-bX$ is fixed across the
allowed permutations. We residualize the 2,000 instruments by weighted
QR. We compute the observed reduced form $a=z'y/(z'z)$ and first stage
$c=z'x/(z'z)$ and the analogous pair $(f_j,h_j)$ for each of 1,999
reshuffles. Every residual sum of squares is positive. The test counts

$$
|a-bc|\leq |f_j-bh_j|.
$$

In both designs $c>\max_j|h_j|$. Each comparison holds on the closed
interval between $(a-f_j)/(c-h_j)$ and $(a+f_j)/(c+h_j)$. Every interval
contains $a/c$. Counting the observation, $p>0.05$ requires at least 100
successful reshuffles. We take the 100th smallest lower endpoint and
100th largest upper endpoint.

  ----------------------------------------------------------------------------------------
                     observed     largest     estimate          low          high       p0
  --------------- ----------- ----------- ------------ ------------ ------------- --------
  Period            0.6098674   0.3350121   -0.2666787   -0.5264897   -0.01512131   0.0365

  Sector by         0.6083658   0.4234436   -0.1435588   -0.4181253    0.10728025   0.2265
  period
  ----------------------------------------------------------------------------------------

        lo       hi   runs       p0
  -------- -------- ------ --------
    -0.526   -0.016      1   0.0365
    -0.418    0.107      1   0.2265

Here observed and largest are $c$ and $\max_j|h_j|$. The second table
gives the book grid in the same row order. We represent the three
floating-point cross products per assignment as exact binary rationals
with `gmp` and verify strict and inclusive counts at both endpoints. We
also match all 2,501 grid decisions and tail counts per design. The
endpoints describe the full real line for these Monte Carlo comparisons.
They retain sampling variation from the saved permutations. Checking
block membership alone cannot establish the exchangeability of the
historical shocks.

### How does a fixed treatment count change school exposure?

We ask how the spillover estimates respond when the same 75 schools
receive new assignments. We hold locations, pupil counts and school
errors fixed. Exactly 25 schools are treated. Let $H_{ij}$ count pupils
in thousands at another school $j$ within 3 km of $i$. With
$N=H\mathbf{1}$, the book generates

$$
X=HD,\qquad Y=0.05D+0.03X-0.02N+\eta .
$$

We check all 1,000 assignments, reconstruct the distance matrix and
residualize each exposure on an intercept, own assignment and any
included density control. The standard errors use HC1. We also check
that replacing $X$ by $X-N/3$ in the regression with $N$ leaves both the
slope and its standard error unchanged in every draw.

                      mean         sd         se   coverage
  ------------ ----------- ---------- ---------- ----------
  Raw            -0.023506   0.012351   0.005393       0.00
  Recentered      0.029767   0.037894   0.015811       0.43
  Controlled      0.030234   0.019688   0.017371       0.92

    ## Maximum discrepancies from fixest

    ##       est        se
    ## 4.989e-15 2.678e-15

The diagonal of $V=\operatorname{Cov}(D)$ is $2/9$ and the off-diagonal
is $-2/(9\cdot74)$. Thus $\operatorname{Cov}(X)=HVH'$ and
$\operatorname{Cov}(D_i,X_i)=-2N_i/(9\cdot74)$. The conditional means of
exposure are $24N_i/74$ for treated schools and $25N_i/74$ for untreated
schools. Eleven schools have no neighbors and hence zero exposure
variance.

For a sharp pair $(a,b)$, we regress $Y-aD-bX$ on an intercept and $N$
and keep the residual $r$ fixed. Let $L=[r,H'r]$. Our two scores are
$S=L'(D-\mathbf{1}/3)$. Their exact covariance is $L'VL$. We compare it
at the true pair with the sample covariance across draws.

                   exact   empirical
  ----------- ---------- -----------
  Direct        0.043395    0.046143
  Spillover     0.039232    0.037038

    ## Cross covariance under the design and across draws

    ## [1] -0.0152007 -0.0160543

### Can we test spillovers without specifying the direct effect?

For the joint test we use $S'(L'VL)^{-1}S$, with a constant statistic
for a numerically singular covariance. For the second test we choose
schools 1, 4, 7 and so on through 73 by school ID alone. We hold their
assignments fixed and permute the remaining 50 labels. Only these 25
focal outcomes enter. At the proposed spillover $b$, the focal responses
$Y_F-bX_F$ remain fixed even if direct effects vary by school. We
residualize these responses on an intercept, density and own assignment.
The test statistic is the absolute cross product with exposure from
nonfocal schools centered at its conditional mean.

For each observed draw and each design we generate 999 new permutations.
We use seed 160750 plus the draw index. We count ties and include the
observation. We reject at $p\leq 0.05$. The first column reports the
first draw's p-value and the second gives the fraction rejected over
1,000 draws.

                         first   rejection
  -------------------- ------- -----------
  Joint (0.05, 0.03)     0.491       0.040
  Joint (0, 0)           0.002       0.957
  Focal 0.03             0.094       0.051
  Focal 0                0.225       0.091

Suppose we have a direct effect and no spillover. Should a rejection
count against us? Yes for the focal test. For the joint test we would be
rejecting a false null. Also we averaged over the original assignment
and the random permutations in bounding size in finite samples. In a
simulation we could easily get more than 0.05. We used complete
randomization here. We still have to argue how the schools were assigned
in the actual study.