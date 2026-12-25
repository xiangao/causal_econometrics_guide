We check Equations 5--8 of `iv-rdd.qmd`. We ask how much of the
difference between the IV estimates and the population complier effect
comes from weighting, from fitted regressions and from the realized
observations.

We rerun the chapter's 8,000 observations. The covariate $X$ is uniform
on $[-1,1]$. Write $\Lambda$ for the logistic function. Assignment $Z$
is Bernoulli with probability $p=\Lambda(0.3+X+2\sin(2.5\pi X))$. We
draw a common independent uniform for the two treatment indicators with
thresholds $a=\Lambda(-1.6+X)$ and $\min(\Lambda(-0.4+X)+0.2,0.95)$.
Their difference is the conditional complier share $c$. Treatment $W$
follows the assigned threshold. The untreated outcome is $1+2X+0.8X^2$
plus independent standard normal noise. The gain is $\tau=0.5+1.5X$.

### Which comparison belongs in each row?

The sample mean gain among compliers is 0.6149. Integrating $c\tau$ and
dividing by the population complier share gives 0.6041. Below we use
each regression's own population comparison. For PLIV we use the ideal
score with true conditional means. The last column divides estimate
minus comparison by the reported standard error.

                  Estimate        SE   Comparison   Distance
  ------------- ---------- --------- ------------ ----------
  Wald             1.83879        NA      1.89229         NA
  Linear 2SLS      0.48632   0.06085      0.55507   -1.12982
  Degree 7         0.49657   0.06950      0.57664   -1.15208
  Forest PLIV      0.51005   0.07188      0.58046   -0.97964

I got back all four estimates and all three standard errors from the
book cache. How far off were we? For the three adjusted estimates we
were about 1.0 to 1.2 reported standard errors too low relative to the
comparison values. Of course this is just one draw so it tells us little
about coverage. For RESET I got 117.022 on 2 and 7,996 degrees of
freedom. Here we test the extra powers of the regressor.

### What can a projection error do?

For a fitted population projection $q$, the coefficient on an
always-taker's treatment effect is proportional to $p-q$. The next table
divides its positive and negative contributions by the first stage,
including the always-taker share $a$ in each integral. RMSE is the root
mean squared difference between $p$ and $q$. We integrate on 40,000
uniform midpoints and repeat with 10,000. All entries change by less
than $10^{-6}$.

                   Stage      RMSE   Positive_AT   Negative_AT   Null_bound
  ------------ --------- --------- ------------- ------------- ------------
  Wald           0.11594   0.29165       0.24253      -0.17102      1.13956
  Linear         0.10048   0.27331       0.22144      -0.22177      1.24156
  Polynomial     0.07097   0.06468       0.07133      -0.07133      0.37974
  Rich           0.06914   0.00000       0.00000       0.00000      0.00000

The last column changes the outcome model. We keep the same assignment
and treatment behavior and set both potential outcomes equal to
$1\{p>q\}$. Every treatment effect is zero. This gives the largest
absolute IV ratio possible for an outcome in $[0,1]$ under zero effects.
We verify the ratio by integrating the two assignment arms separately.
The linear projection permits a slope above one.

### What do the fitted forests imply on fresh observations?

I kept the original five folds and all three fits in each fold with 500
trees of maximum depth five. I can then get back every prediction for
the observations I left out and calculate the pooled coefficient and its
standard error again. What if I took another sample from this population
and didn’t fit the functions again? We integrate over these new draws.

Write $v=p(1-p)$ and let $m,l,r$ estimate the conditional means of
$Z,Y,W$. For each fold the two corrections to $E[vc\tau]$ and $E[vc]$
are

$$
e_Y=E[(p-m)(E[Y\mid X]-l)],\qquad
e_W=E[(p-m)(E[W\mid X]-r)].
$$

We split the integration domain at every fitted threshold of all three
forests and add a regular grid. We use eight Gauss--Legendre nodes per
interval. Repeating with four changes the displayed moments by less than
$10^{-9}$. We also integrate over the two assignment arms to check both
formulas. The split count below is the number of distinct
instrument-forest thresholds. RMSE is for the instrument propensity on
fresh observations.

    size   splits           ey          ew        rmse
  ------ -------- ------------ ----------- -----------
    1600     3162   -0.0001452   0.0005378   0.0499694
    1600     3019   -0.0004052   0.0002739   0.0502594
    1600     3205   -0.0001192   0.0004819   0.0468497
    1600     3043    0.0003088   0.0008455   0.0519664
    1600     2968    0.0005711   0.0005696   0.0542005

I get 0.57655 with these fits if I average the moments before I divide.
I get 0.58046 if I know the means. In the original sample I got 0.51005.
I have kept the particular fits I got so I wouldn’t interpret the
calculation on new data as estimating a probability limit.

### How sensitive is Equation 8?

We add the inverse-weighted ratio to the chapter's comparison. We use
the known propensity, a full-sample logit with the true linear and sine
terms, and the held-out propensity predictions from the same DoubleML
fit. We clip at 0.01 and 0.99. Stage is the average weighted treatment.
Here RMSE uses the 8,000 realized covariates.

             Estimate     Stage   Clipped      RMSE
  -------- ---------- --------- --------- ---------
  True        0.50912   0.41944         0   0.00000
  Logit       0.66084   0.44888         0   0.01474
  Forest      0.10327   0.42728        32   0.04993

The estimated moment changes at first order in the propensity error. For
assignment-arm means $u_1,u_0$, the conditional correction is
$(p-q)(u_1/q+u_0/(1-q))$. Using the clipped forests on fresh draws
yields a ratio of 0.29193. The realized ratio also depends on a few
large weights. We vary the lower bound and use one minus that bound as
the upper limit.

    bound   clipped   max_weight     stage   estimate
  ------- --------- ------------ --------- ----------
    0.005         0     131.8102   0.41932   -0.00878
    0.010        32     100.0000   0.42728    0.10327
    0.020       139      50.0000   0.43986    0.35902
    0.050       461      20.0000   0.44307    0.67665

How much should I trim? I tried these bounds to see how much difference
it makes. In fact the true probability goes from about 0.063 to 0.964 so
with the last choice I’d even trim some of the true values. This doesn’t
tell me how to pick the bound.

We used `DoubleML` 1.0.2, `ranger` 0.18.0 and `ivreg` 0.6.8. The
[reproduction code](../code/iv_rich.R) uses five workers for fold
integration and one thread per forest. The [score
identity](../oracle-clt/ProfileInference/RichIVDrift.lean), [fitted
weighting
theorem](../oracle-clt/ProfileInference/RichIVConsistency.lean) and
[fixed forest result](../oracle-clt/ProfileInference/RichIVForest.lean)
state the formal assumptions.
