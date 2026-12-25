We check Equations 8--13 of `did-continuous.qmd` at R book commit
`9068c14`. We ask whether the observed store counts identify a separate
slope in every cohort and year, what changes when we allow cohort
trends, and how the estimates aggregate across counties. The outcome is
log retail employment. A cohort is defined by its first opening year.

## Within-cell information

Suppose we want two coefficients on the number of stores. Do we have
enough variation? First I checked when each county had a positive count.
We have a balanced panel of 1,288 counties from 1977 to 1999. Nobody has
a store before the first opening and we always have at least one
afterwards. We can use the same 395 never treated counties for
comparison throughout. We have nine years before anybody gets a store.
So we can use the [rank
criterion](../oracle-clt/ProfileInference/StaggeredRank.lean) for both
regressions.

In a through-origin model a single positive count identifies the slope
once we have accounted for the fixed effects. With $w$ and $w^2$ we need
two distinct positive counts in each cell. For counts $u,v$ the
determinant is $uv(v-u)$. We check the cell counts directly and verify
the predicted ranks by QR after removing the fixed effects, with and
without trends.

    Cohort   Year   Counties   Stores
  -------- ------ ---------- --------
      1997   1997         26        1
      1997   1998         26        1
      1998   1998         23        1

In each of these three cells I can estimate the sum of the coefficients.
How would I tell them apart? Everywhere else we have at least two
different positive counts. I get rank 207 out of 210 for the quadratic
in either case. Even if I put in just one slope I have to extrapolate to
go from one store to two in those three cells.

## Independent regression and covariance calculation

We execute the book's `load`, `cells`, `agg` and `trend` chunks in
order. Separately we build the 105 interaction columns from the positive
county-year rows and order them by calendar year. We subtract county and
year means and add the overall mean. For the second fit we project the
transformed outcome and interactions off the 14 transformed cohort
trends. Centering calendar time at 1985 changes only the county
intercepts.

For the resulting design $X=QR$ and response $y$, write $W=R^{-1}Q^\top$
and $u=y-XWy$. We check that $WX=I$ and that $W$ annihilates the county
and year indicators and any included cohort trends. We form the
contribution $v_i=\sum_t W_{\cdot,it}u_{it}$ from all dates of county
$i$. With $n$ observations and $G$ counties the covariance is

$$
V=\frac{G}{G-1}\frac{n-1}{n-K}\sum_i v_i v_i^\top .
$$

The default correction in `fixest` uses $K=128$ without trends and
$K=142$ with trends. We check both values from the fitted objects. For
each contrast we compute the standard error directly from the weighted
contributions and check it against the quadratic form using $V$.

  Check          Baseline   Trends
  -------------- ---------- ----------
  slopes         9.65e-14   2.86e-13
  covariance     2.51e-15   7.27e-15
  estimates      9.17e-14   2.86e-13
  SE             2.27e-14   9.78e-14
  variance       3.79e-19   1.19e-18
  reproduction   1.57e-13   5.96e-14
  county         1.81e-14   8.78e-15
  year           1.49e-14   7.00e-15
  trend          0.00e+00   1.06e-13

  : Maximum absolute differences or deviations from the stated
  identities.

In the first four rows I checked against the book. I did this for each
slope, every element of the covariance matrix and each of the 15
averages and its standard error. In the other rows I checked the
variance and design identities on this panel. Could I then claim
coverage? Recall the [two-county
example](../oracle-clt/ProfileInference/StaggeredSaturated.lean). Even
getting the covariance right won’t tell us that.

## Effects by exposure

What goes in the overall average? I gave each of the 7,880 treated
county-years the same weight. I counted county-years again for each
exposure. Check that the weights on each row add to one. For the last
column I took the cohort trends I fitted the second time and ran the
first regression on them. By the [projection
identity](../oracle-clt/ProfileInference/StaggeredTrend.lean) I should
get the difference in the two estimates for every cell.

  -----------------------------------------------------------------------------
  Exposure     County-years     Baseline (SE)       Trends (SE) Projected trend
  ---------- -------------- ----------------- ----------------- ---------------
  0                     893 0.02907 (0.00409) 0.00492 (0.00332)         0.02415

  1                     872 0.04390 (0.00423) 0.01959 (0.00338)         0.02430

  2                     849 0.03572 (0.00443) 0.01129 (0.00348)         0.02443

  3                     823 0.03008 (0.00456) 0.00703 (0.00361)         0.02305

  4                     798 0.02861 (0.00478) 0.00604 (0.00388)         0.02257

  5                     745 0.03158 (0.00513) 0.00730 (0.00412)         0.02427

  6                     697 0.03436 (0.00552) 0.01063 (0.00461)         0.02373

  7                     599 0.04115 (0.00632) 0.02001 (0.00542)         0.02114

  8                     511 0.04587 (0.00723) 0.02358 (0.00641)         0.02230

  9                     398 0.04802 (0.00815) 0.02738 (0.00830)         0.02064

  10                    280 0.06238 (0.01039) 0.03730 (0.01108)         0.02509

  11                    203 0.06707 (0.01206) 0.04223 (0.01465)         0.02484

  12                    143 0.07059 (0.01603) 0.05872 (0.02003)         0.01187

  13                     69 0.08949 (0.02096) 0.09254 (0.03017)        -0.00304

  overall              7880 0.03860 (0.00505) 0.01564 (0.00455)         0.02296
  -----------------------------------------------------------------------------

I get the decomposition to within 1.80e-14 in all 105 cells. Overall we
can account for about 0.023 log points by projecting the trend. Look at
exposure 13. We get the opposite sign. By then all we have left is the
1986 cohort. Of course we still don’t know which trend we would have
seen without Walmart.

## One store and the observed store counts

Say I want the mean gain for the 118 counties that first got a store in
1990. Do I just read off the coefficient for one store? With one dose
variable and limited selection I have to multiply the cohort slope by
the mean count for that cohort and year. We give both answers in logs.

  -------------------------------------------------------------------------
    Year Mean count One store Mean gain One store, trends Mean gain, trends
  ------ ---------- --------- --------- ----------------- -----------------
    1990      1.085   0.01653   0.01793           0.01033           0.01121

    1991      1.237   0.03963   0.04903           0.03119           0.03859

    1992      1.347   0.03324   0.04479           0.02381           0.03208

    1993      1.432   0.02899   0.04151           0.01778           0.02547

    1994      1.525   0.02866   0.04372           0.01652           0.02520

    1995      1.602   0.02676   0.04286           0.01424           0.02281

    1996      1.627   0.02639   0.04294           0.01274           0.02073

    1997      1.678   0.02739   0.04596           0.01251           0.02098

    1998      1.720   0.02728   0.04693           0.01226           0.02109

    1999      1.746   0.02662   0.04648           0.01068           0.01865
  -------------------------------------------------------------------------

Suppose I multiplied each slope by the mean number of stores in its
cohort and period and then took the average. I would be answering a
different question. In Equation 13 we just average the slopes in the
one-store columns over the cohorts we can use. We need linearity and
limited selection for both interpretations. When we fit a separate trend
for each cohort we also have to extrapolate that trend for the untreated
outcome.

We used R 4.6.2, `data.table` 1.18.4 and `fixest` 0.14.2. The [R
source](../code/dose_staggered.R) keeps the chapter fits separate from
the independent calculations.
