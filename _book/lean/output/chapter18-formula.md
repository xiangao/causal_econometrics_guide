We check Equation 1 and the chunks `dgp`, `gformula` and
`gformula-partial` in `g-methods.qmd` at R book commit `9068c14`. We
want to separate three sources of error. A regression may target the
wrong contrast. The fitted coefficients vary across samples. Simulation
adds further variation when we average the fitted outcome regression.

### The intervention

Write $X=L_0$, $A=A_0$, $M=L_1$ and $B=A_1$. We draw independent
standard normals $X,V,E$ and use fresh uniform draws for the two
treatment decisions. With $p(x)=\operatorname{logit}^{-1}(-0.5+0.8x)$,

$$
\begin{aligned}
A\mid X&\sim\mathrm{Bernoulli}(p(X)),& M&=X/2+A+V,\\
B\mid X,A,M&\sim\mathrm{Bernoulli}(p(M)),& Y&=(A+B+M+X)/2+E.
\end{aligned}
$$

The book uses 5,000 subjects and seed 1. If we set $(A,B)=(a,b)$, we
obtain $Y(a,b)=a+b/2+3X/4+V/2+E$. Always versus never gives 1.5. Early
only versus never gives 1. In both contrasts we set the second
treatment, so early treatment cannot change it.

### Identification

For the regime $(a,b)$, let $m(x,l)=E[Y\mid X=x,A=a,M=l,B=b]$. We assume
consistency, sequential exchangeability and positivity for the two
prescribed actions. Then

$$
E[Y(a,b)] = \int\!\!\int m(x,l)\,dP(l\mid x,A=a)\,dP(x).
$$

Why don’t we just average over the people who followed both decisions?
We would select on the intermediate covariate. Given baseline we want
its distribution among those who took the first treatment we specified.
We use exchangeability and consistency at the last decision to get the
conditional mean for this group. Going back one step we average over the
intermediate covariate in the group. By exchangeability at the first
decision we can then use the original distribution of the baseline to
finish the averaging.

### Where the slope sums go wrong

Let $a,b,d$ be the coefficients on $A,B,M$ in the full outcome
regression including an intercept and $X$. Let $k$ be the coefficient on
$A$ in the regression of $M$ on $1,X,A$. The fitted g-formula contrast
is $g=a+b+dk$. Summing the two full outcome slopes drops $dk$.

Let $\pi$ be the coefficient on $A$ in the regression of $B$ on $1,X,A$.
Let $\gamma$ be the coefficient on $B$ in the regression of $M$ on
$1,X,A,B$. Applying the normal equations twice gives the short
regression slopes

$$
a_s=a+dk-d\gamma\pi,\qquad b_s=b+d\gamma.
$$

Thus their sum exceeds $g$ by $d\gamma(1-\pi)$ when that product is
positive. For the book sample, $\pi=$ 0.202357 and $\gamma=$ 0.683153.
We computed both by regression and residual cross-products. The largest
discrepancy among these checks was 6.77e-15. The regime row reports
early only versus never, always versus early only and their sum.

                 Early      Late        Sum
  --------- ---------- --------- ----------
  Omit        0.978720   0.83431   1.813030
  Include     0.544931   0.50328   1.048212
  Regimes     1.045706   0.50328   1.548986

### Population projections

We integrate directly. We sum over both Bernoulli draws with their
conditional probabilities and integrate the two independent normals
$X,V$ by Gauss--Hermite quadrature. We replace $Y$ by its conditional
mean and solve the weighted normal equations. The columns give the
number of nodes for each normal.

                         40          80         120
  ------------- ----------- ----------- -----------
  pi              0.1703128   0.1703128   0.1703128
  gamma           0.7056971   0.7056971   0.7056971
  early           0.9399054   0.9399054   0.9399054
  late            0.8528485   0.8528485   0.8528485
  total           1.7927539   1.7927539   1.7927539
  adjusted        1.0000000   1.0000000   1.0000000
  selection       0.1625556   0.1625556   0.1625556
  first_noise     0.2097238   0.2097238   0.2097238
  residual        0.2101972   0.2101972   0.2101972

We get the last two columns to agree to within 3.55e-15. Of course we
did this on the computer. For the sign we can just use inequalities.

Write $R$ for the residual of $A$ on $1,X$, and $S$ for that of $B$ on
$1,X,A$. Then $E[SM]=E[V B]$. By independence and mean zero of $V$,

$$
E[VB]=E[V\{p(X/2+A+V)-p(X/2+A)\}]>0.
$$

The integrand is strictly positive for $V\ne 0$. Hence $\gamma>0$. To
check $\pi<1$, write $\Delta=p(M)-p(1/2+V)$. Independence of $V$ from
$(X,A)$ and $E[R]=0$ give $E[RB]=E[R\Delta]$. The logistic derivative
bound gives $|p'|\le 1/5$, so $\Delta^2\le(X^2+1)/50$. The variance left
after projection satisfies

$$
E[R^2]\ge E[p(X)(1-p(X))]\ge 0.13.
$$

Therefore $2E[R\Delta]\le E[R^2]+0.04<2E[R^2]$. Dividing gives $\pi<1$.
These bounds establish the direction of the bias in the population. The
exact sample decomposition imposes no sign.

### What did the random draws change?

We reran the book chunks. The data matched their cache and the maximum
change in fitted coefficients and reported means was 0. We also
evaluated the fitted conditional mean of $M$ directly. Here `mc` is the
simulated mean minus the exact mean for the fitted model.

                       exact          book            mc
  ------------ ------------- ------------- -------------
  Always          1.53511533    1.53411227   -0.00100306
  Early only      1.03183526    1.03083220   -0.00100306
  Never          -0.01387098   -0.01424882   -0.00037785

The fitted contrast is 1.5489863. The book's simulation gives 1.5483611.
Conditional on the data, each regime uses $N=5000\times100$ normal
draws. With independent streams the standard deviation of the contrast
is $|d|\hat\sigma_M\sqrt{2/N}=$ 0.0009558. We regenerated both streams
from seed 99. Restarting seed 99 for early only repeats the
always-treated stream. The two simulation errors agree exactly up to
rounding, so the always versus early-only difference equals the fitted
late coefficient. Reusing one common vector of shocks for always and
never also gives 1.5489863 here.

### When does plugging in a conditional mean work?

Fix the baseline and the two actions. An $M B$ interaction is linear in
$M$. A binary $M$ also permits exact substitution when the outcome mean
is affine in $M$. For a term $cM^2$, integration adds
$c\operatorname{Var}(M\mid X,A)$ to the prediction at the mean. This
contribution can cancel in a contrast when it is common to both regimes.

We checked $c=0.35$ at the fitted means under early treatment. For
continuous $M$ we used the fitted Gaussian model. For a separate binary
example we applied the logistic function to these fitted means to obtain
success probabilities. We report the maximum absolute discrepancy for
each affine model and the mean gap for each quadratic model.

    ## continuous_affine continuous_square     binary_affine     binary_square
    ##      3.108624e-15      3.404498e-01      8.881784e-16      6.688468e-02

### Repeated samples

We used seeds 180001 through 181000 and generated all 5,000 observations
again each time from the same equations. In each of the 1,000 samples we
fitted both outcome regressions and the regression for the intermediate
variable. We can just plug in the means to get the fitted difference
between regimes exactly. We give the Monte Carlo standard error of the
average in the last column.

                target    average         sd       mcse
  --------- ---------- ---------- ---------- ----------
  Omit        1.792754   1.793881   0.043635   0.001380
  Include     1.000000   1.000195   0.046119   0.001458
  Regimes     1.500000   1.501032   0.043570   0.001378

Which answer would we expect to get if we intervened? Only in the last
case do we target the difference in mean outcomes under the two
interventions. In the first two we get sums of population projection
coefficients. Also, here we vary the sample. We would get a different
measure of variability simulating repeatedly from a single fit.