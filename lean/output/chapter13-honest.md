The chapter estimates the change in log retail employment at the first
Walmart opening. We check the covariance used for the event-time
estimates, reproduce the published sensitivity calculation and invert
the same test after matching the covariance to the estimand. We use the
R manuscript at `9068c14` and its `dc-wm-honest` chunk. The [proposed
correction](chapter13-honest.patch) is separate from the book checkout.

## Which rows enter the covariance?

The fitted model includes county and year effects. The 395 never-treated
counties supply the comparison. The reference year is the year before
first entry. The model reports 35 event-time estimates but returns a
$308\times308$ covariance matrix for the underlying cohort and date
coefficients. The chapter takes the positions of the 11 selected
estimates in the first vector and uses them in the second matrix.

    Event time   Estimate Chapter covariance row     SE used   Aligned SE
  ------------ ---------- ------------------------ --------- ------------
            -6   -0.03540 year::-17:cohort::1995     0.02991      0.00695
            -5   -0.02403 year::-17:cohort::1996     0.05329      0.00585
            -4   -0.01300 year::-17:cohort::1997     0.05253      0.00469
            -3   -0.00794 year::-17:cohort::1998     0.05067      0.00342
            -2   -0.00322 year::-17:cohort::1999     0.06713      0.00216
             0    0.02483 year::-16:cohort::1993     0.02504      0.00264
             1    0.05645 year::-16:cohort::1994     0.02973      0.00384
             2    0.05667 year::-16:cohort::1995     0.02726      0.00473
             3    0.05749 year::-16:cohort::1996     0.04930      0.00589
             4    0.06200 year::-16:cohort::1997     0.05116      0.00688
             5    0.07037 year::-16:cohort::1998     0.04888      0.00808

For entry the chapter selects the 1993 cohort sixteen years before
adoption. We keep the same estimated effects and aggregate the cohort
covariance on both indices. For weights $A_{eg}$ proportional to cohort
size among cohorts observed at exposure $e$, the coefficient vector is
$A\hat b$ and its covariance is $A V A^\top$. Here the columns of $A$
index cohort-period cells. Each row is zero outside the selected
exposure.

We independently construct each coefficient from changes relative to the
reference year. We center county changes separately within each cohort
and the never-treated counties. We multiply by the signed group weights
and sum the outer products by county, using the same finite-sample
correction. We also check `fixest`'s displayed standard errors and the
internal `sunab_beta_vcv` helper in this version of `HonestDiD`.

  Check                                  Error
  -------------------------------------- ----------
  Weighted effects                       1.39e-17
  Direct changes                         9.28e-14
  Displayed standard errors              8.67e-19
  Helper coefficients                    1.39e-17
  Helper covariance                      1.36e-20
  Covariance from county contributions   2.81e-16

## How do the intervals change?

The conventional interval uses the entry estimate alone. The sensitivity
analysis bounds absolute second differences of the differential
untreated trend by $M$. The table reports the smallest and largest
accepted grid points. The first column reproduces the source chunk. The
second uses the same data, weights and settings with the aligned
covariance.

  Method         Chapter                 Aligned
  -------------- ----------------------- ----------------------
  Conventional   \[-0.02426, 0.07391\]   \[0.01965, 0.03001\]
  M = 0          \[-0.12283, 0.16595\]   \[0.01539, 0.02787\]
  M = 0.005      \[-0.12608, 0.16963\]   \[0.01117, 0.03213\]
  M = 0.010      \[-0.13040, 0.17335\]   \[0.00635, 0.03692\]

Can we rule out zero? Yes, with all three aligned sensitivity intervals
if we are willing to impose the smoothness restriction. Recall we are
looking at the first store. We can’t conclude what one more store would
do at every dose.

## Checking the optimization

We reconstruct the second-difference matrix from an identity matrix. We
remove the normalized date and retain the six rows involving a
post-entry date and their negatives. This is the default for multiple
post-entry dates in `computeConditionalCS_DeltaSD`. Four rows involving
only pre-entry dates drop out. The calculation uses five leads, but
among the lead estimates only year $-2$ enters these retained moments.

Let $x=\hat\beta_{-2}+\hat\beta_0$, $s$ be the standard error of this
sum, and $S$ the largest standard error among the six second
differences. The five later treatment effects are free. Continuing the
violation linearly after entry makes the last five differences zero. For
a proposed entry effect $\theta$ the minimum slack is

$$
\eta(\theta)=\max\left\{\frac{|x-\theta|-M}{s},-\frac{M}{S}\right\}.
$$

Set the curvature to zero and try the calculation by hand. With the
centered Gaussian draws in pairs I only have to standardize the first
row and take absolute values to get the simulated least-favorable
statistic. I used seed zero and the very same 1,000 draws to compare the
empirical quantile with the one from the package’s linear programs.

  Input               s           S         LP     Direct      Exact
  --------- ----------- ----------- ---------- ---------- ----------
  Chapter     0.0734829   0.1190198   2.872967   2.872967   2.807034
  Aligned     0.0032044   0.0040931   2.858819   2.858819   2.807034

The first-stage probability is $\kappa=0.005$ and the total size is
$\alpha=0.05$. For first-stage cutoff $L$, the conditional critical
value $c$ satisfies

$$
\Phi(c)=\Phi(L)-\frac{\alpha-\kappa}{1-\kappa}
\{\Phi(L)-\Phi(-M/S)\}.
$$

Inverting the continuous test gives $x\pm(M+sc)$. We check all 1,000
decisions for each of three values of $M$ and two covariance inputs. The
first interval uses the simulated cutoff and the second uses the exact
Gaussian cutoff. Neither interval is rounded to grid points.

  Input           M Simulated               Exact                     Matched
  --------- ------- ----------------------- ----------------------- ---------
  Chapter     0.000 \[-0.12298, 0.16620\]   \[-0.12242, 0.16563\]        1000
  Chapter     0.005 \[-0.12703, 0.17024\]   \[-0.12648, 0.16969\]        1000
  Chapter     0.010 \[-0.13110, 0.17431\]   \[-0.13056, 0.17377\]        1000
  Aligned     0.000 \[0.01531, 0.02791\]    \[0.01533, 0.02789\]         1000
  Aligned     0.005 \[0.01108, 0.03214\]    \[0.01109, 0.03212\]         1000
  Aligned     0.010 \[0.00624, 0.03698\]    \[0.00625, 0.03696\]         1000

## How much can grid rounding cost?

We use a Gaussian reference experiment with a true entry effect of zero,
mean violation $+M$ and the indicated covariance held fixed. We
calculate probabilities analytically. This exercise treats each
covariance as if it were the population input. The chapter matrix does
not estimate the covariance of the selected event-time estimates.

Let $r=M+sc$. If the nearest grid points on either side of zero are $l$
and $u$, the reported interval covers zero exactly when
$u-r\le x\le l+r$. We integrate this event under $x\sim N(M,s^2)$. The
simulated columns hold the seed-zero first-stage cutoff fixed.

  Input           M      Exact   Exact grid   Simulated   Simulated grid
  --------- ------- ---------- ------------ ----------- ----------------
  Chapter     0.000   0.950000     0.949197    0.950891         0.950101
  Chapter     0.005   0.955628     0.954896    0.956412         0.955691
  Chapter     0.010   0.959824     0.959149    0.960523         0.959858
  Aligned     0.000   0.950000     0.948039    0.950714         0.948777
  Aligned     0.005   0.957403     0.955739    0.957760         0.956108
  Aligned     0.010   0.952716     0.950748    0.953073         0.951117

For the aligned inputs at $M=0$ the continuous exact rule has coverage
0.95. Rounding inward reduces it to about 0.9480. The seed-zero grid
gives about 0.9488. These are reference probabilities. They do not
measure repeated-sample coverage for the county panel.

We used `fixest` 0.14.2 and `HonestDiD` 0.2.8. See the
[calculations](../code/dose_honest.R) and [direct
comparisons](../code/dose_leads.R).
