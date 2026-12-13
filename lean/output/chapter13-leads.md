We compare the two regressions described after Equation 13 in
`did-continuous.qmd` at R book commit `9068c14`. The outcome is log
retail employment. We ask whether using post-entry county-years changes
coefficients on dates before entry.

## Panel and regressions

We run the chapter's untreated regression and aggregation code up to the
plotting call. The balanced panel contains 1,288 counties from 1977 to
1999. The 395 never-treated counties have zero stores throughout. Every
adopting county has a positive store count from entry onward. Thus
dropping positive counts keeps the same pre-entry dates for all members
of each cohort. This equivalence would need checking again if stores
could close.

We use county and year effects throughout. A lead is a cohort-year
indicator for a date at least two years before entry. Each cohort's last
pre-entry year is the reference. The untreated-only regression has 203
leads. The full regressions keep those columns and add post-entry
interactions in 105 cells. We fit a binary indicator, the store count,
or both. In the last fit we retain the indicator and omit the redundant
count in each of three cells with only one count. We run the three full
regressions on separate workers.

## Direct comparisons and clustered covariance

For county $i$ we subtract the reference outcome from the outcome at the
lead date to obtain $\Delta_i$. We compute the difference between the
mean change in cohort $g$ and in the never-treated group. For each lead
the contribution of a member of cohort $g$ is
$(\Delta_i-\bar\Delta_g)/N_g$. The contribution of a never-treated
county is $-(\Delta_i-\bar\Delta_0)/N_0$. Other counties contribute
zero. The cross product of this county-by-lead matrix gives the
uncorrected clustered covariance, denoted CR0.

We compare each regression to those direct calculations, over all 203
coefficients and all entries of the covariance matrix. We repeat the
untreated-only fit with a tighter fixed-effect tolerance to distinguish
numerical error from the degrees-of-freedom correction.

  Fit                        n     K   Multiplier       Lead        CR0    Wald
  -------------------- ------- ----- ------------ ---------- ---------- -------
  Untreated              21744   226     1.011241   1.98e-13   3.20e-09   748.7
  Untreated, tight       21744   226     1.011241   8.01e-14   1.50e-11   748.7
  Binary                 29624   331     1.012051   1.64e-12   1.24e-13   748.1
  Dose                   29624   331     1.012051   7.25e-02   1.73e-03   852.5
  Indicator and dose     29624   433     1.015588   1.58e-12   1.23e-13   745.5

The lead and CR0 columns give maximum absolute discrepancies from the
direct comparison. The multiplier is $G(n-1)/[(G-1)(n-K)]$, where $G$ is
the number of counties and $K$ is the parameter count used by `fixest`.
We verify this relation for every covariance entry in each fit. The last
column gives the joint statistic $\hat\ell^\top V^{-1}\hat\ell$ for all
203 leads, using the corrected covariance. Equality of the coefficients
and CR0 still permits different corrected standard errors and test
statistics. We make no claim about the finite-sample null distribution
of this statistic.

## What changes when we use counts?

The [residual
identity](../oracle-clt/ProfileInference/StaggeredLeadWeight.lean)
expresses each full estimate as the untreated-only comparison minus the
same comparison applied to the full fit's residuals. We check every
cell. For the event-time averages we weight the available cohorts by
their numbers of counties.

  -----------------------------------------------------------------------------
    Year           Untreated              Binary                Dose        Gap
  ------ ------------------- ------------------- ------------------- ----------
      -2  -0.00322 (0.00216)  -0.00322 (0.00216)  -0.03310 (0.00576)   -0.02987

      -3  -0.00794 (0.00342)  -0.00794 (0.00342)  -0.03771 (0.00667)   -0.02977

      -4  -0.01300 (0.00468)  -0.01300 (0.00469)  -0.04359 (0.00756)   -0.03059

      -5  -0.02403 (0.00584)  -0.02403 (0.00585)  -0.05582 (0.00856)   -0.03178

      -6  -0.03540 (0.00694)  -0.03540 (0.00695)  -0.06805 (0.00949)   -0.03265

      -7  -0.04400 (0.00809)  -0.04400 (0.00809)  -0.07757 (0.01055)   -0.03357

      -8  -0.05593 (0.00907)  -0.05593 (0.00908)  -0.09038 (0.01146)   -0.03445

      -9  -0.06758 (0.00998)  -0.06758 (0.00999)  -0.10241 (0.01233)   -0.03482

     -10  -0.07513 (0.01111)  -0.07513 (0.01111)  -0.11461 (0.01322)   -0.03948

     -11  -0.08627 (0.01205)  -0.08627 (0.01205)  -0.12792 (0.01384)   -0.04165

     -12  -0.09211 (0.01309)  -0.09211 (0.01310)  -0.13310 (0.01474)   -0.04099

     -13  -0.09923 (0.01412)  -0.09923 (0.01413)  -0.13929 (0.01575)   -0.04006

     -14  -0.11048 (0.01504)  -0.11048 (0.01504)  -0.14349 (0.01662)   -0.03300

     -15  -0.11833 (0.01620)  -0.11833 (0.01621)  -0.14826 (0.01792)   -0.02993

     -16  -0.12851 (0.01787)  -0.12851 (0.01788)  -0.15942 (0.01971)   -0.03091

     -17  -0.14509 (0.02147)  -0.14509 (0.02148)  -0.16445 (0.02294)   -0.01936

     -18  -0.14681 (0.02554)  -0.14681 (0.02555)  -0.15522 (0.02736)   -0.00840

     -19  -0.18324 (0.03271)  -0.18324 (0.03273)  -0.18241 (0.03468)    0.00082

     -20  -0.18906 (0.03815)  -0.18906 (0.03816)  -0.17576 (0.03861)    0.01330

     -21  -0.18490 (0.05126)  -0.18490 (0.05128)  -0.16897 (0.05232)    0.01592

     -22  -0.19308 (0.07894)  -0.19308 (0.07897)  -0.17596 (0.08046)    0.01712
  -----------------------------------------------------------------------------

The largest absolute difference between individual coefficients is
0.07246 log points for the 1990 cohort in 1985. The residual identity
holds within 3.37e-16 across all cells. The largest absolute difference
between event-time averages is 0.04165 log points.

## Can effects after entry produce a lead?

We keep the county design and replace employment with a constructed
outcome. For the 1990 cohort we compare 1988 with 1989. Write $w_{gt}$
for the weights on individual observations in that comparison. They are
$1/N_{1990}$ in the target cohort and $-1/N_0$ among never-treated
counties in 1988. They have opposite signs in 1989 and are zero
elsewhere.

Every untreated outcome is zero. For cohort $h$ with reference date
$b_h$, the post-entry outcome is

$$
z_{ht}=\frac{w_{h,b_h}-w_{0,b_h}+w_{0,t}}{1/N_{1990}+1/N_0}.
$$

This gives $-1$ in all post-entry years of the target cohort. Other
cohorts use their own reference dates. The normalization fixes the
scale. We use the store counts as regressors and fit the same full
model.

  Fit              Lead
  ----------- ---------
  Untreated     0.00000
  Full dose     0.83562

The full regression attributes some of the omitted post-entry level
shifts to a lead. The
[proof](../oracle-clt/ProfileInference/StaggeredLeadLeakage.lean)
guarantees a positive coefficient whenever the target cohort has a post
cell whose dose columns cannot fit a constant. The magnitude here comes
from the Walmart design and our normalization. It is not an employment
estimate.

We used R 4.6.2, `data.table` 1.18.4 and `fixest` 0.14.2. See the [R
code](../code/dose_leads.R) and [chapter chunk
loader](../code/dose_staggered.R).
