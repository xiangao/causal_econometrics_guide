We check the identification arguments and the inference section of
`shift-share-iv.qmd` at book commit `9068c14`. We rerun `sim-data`,
`naive-ols`, `rotemberg` and `bad-shares`. We compare the saved inputs,
the fitted coefficients and standard errors, the weights and the
reduced-form contributions with the chapter cache. We use `fixest` for
the two regressions. We leave the two unevaluated China shock sketches
outside this exercise.

### What is held fixed?

We ask how often the intervals cover $\beta=0.5$ when we redraw the
twenty industry shocks. With the 500 fixed regional rows and an
intercept, let $S$ be the matrix of shares and $F$ its column-centered
version. We use the centered model

$$
X=Fg+a,\qquad Y=0.5X+u,\qquad g\sim N(0,I_{20}).
$$

The vector $a$ contains the regional confounder multiplied by 0.3 and
treatment noise. The vector $u$ contains the confounder and outcome
noise. In the modified design it also includes $0.6v$. We recover these
fixed regional terms from the stored data. For the matched comparison we
hold the modified regional terms fixed and restore the original shares.
Only the last two designs isolate the change in shares. We use the same
shock vectors for all three.

### Which slope solves the expected moment?

The first two columns give the sample variance of treatment and its
covariance with the full structural disturbance. The design columns
average these moments over the shocks, conditional on $S,a,u$. The OLS
root is the true slope plus the ratio of the two expected cross
products. We do not average fitted slopes.

    ##          sample_var sample_cov      ols design_var design_cov     root
    ## original  0.3247369  0.3087771 1.450853  0.3220219  0.3045420 1.445718
    ## matched   0.3258004  0.3069734 1.442213  0.3147907  0.3053386 1.469974
    ## modified  0.3231522  0.3467187 1.572927  0.3096896  0.3053386 1.485950

With $P=F'F$, $r=F'u$ and $h=F'a$, the IV numerator at the truth is
$g'r$ and the denominator is $g'Pg+g'h$. Its expectation is
$\operatorname{tr}(P)$. The numerator has expectation zero even when $S$
and $u$ are related. Below we compare expected and simulated
denominators, score means and score standard deviations.

    ##          target_stage    stage   mean_score target_sd    sim_sd
    ## original     67.76786 67.74433  0.005030998  8.126994  8.131823
    ## matched      67.76786 67.74188 -0.016447272  8.730180  8.751896
    ## modified     65.22244 65.19510  0.034618880 19.867214 19.908557

### Which shock regression reproduces the regional fit?

To go from regions to industries first take the controls out of
treatment and outcome. For a given industry use its shares to average
the residuals. What weight should we give this industry in the
regression? Just add up the shares we used to take the average. We left
the intercept out of the shock regression in the weighted column. Then
we put it in and tried it with and without weights. In the last column
we give HC0 with weights and an intercept.

In rows three and four we rebuild the instrument using only the first
ten industries and keep the original $X,Y$. Row four adds the included
share total to the regional controls. In row three the intercept at
shock level changes the moment because the total varies across regions.

    ##                region  weighted intercept unweighted        HC0
    ## original    0.5308657 0.5308657 0.5308657  0.5368005 0.08922695
    ## modified    0.7981269 0.7981269 0.7981269  0.6901232 0.28882411
    ## ten         0.5150529 0.5150529 0.5285336  0.5290910 0.11923769
    ## ten_control 0.5270553 0.5270553 0.5270553  0.5277936 0.11784549

### Which effects pass the shock tests?

For a proposed effect $t$ we regress $g$ on an intercept and
$w(t)=F'(Y-tX)$. Under the null $w(t)=r$ is fixed. With spherical
Gaussian shocks and a common mean, the slope statistic has the Student
law with 18 degrees of freedom. We invert the test and check the
statistic at both endpoints. All three sets are bounded here. The
reported statistics and probabilities test 0.5.

    ##                 iv        lo        hi      abs_t         p
    ## original 0.5308657 0.2559538 0.7815264 0.24744330 0.8073656
    ## matched  0.5115642 0.2261988 0.7780206 0.08877942 0.9302375
    ## modified 0.7981269 0.1464994 1.3456094 1.01517917 0.3234727

Separately, with independent fair signs conditional on shock magnitudes,
we count all $2^{20}$ sign patterns. We compare absolute scores,
including both ties. Reversing every sign gives the second tie. We check
that widening the numerical tolerance a hundredfold still includes only
two ties.

    ##          zero.extreme      zero.p half.extreme     half.p
    ## original        26472 0.025245667       763250 0.72789192
    ## matched         15688 0.014961243       962334 0.91775322
    ## modified        14836 0.014148712       580120 0.55324554

### How concentrated is the score variance?

With unit shock variances industry $k$ contributes $r_k^2/\sum_j r_j^2$
of the score variance. The effective count is the inverse sum of squared
contributions. It concerns residual loadings and can differ
substantially from the number of industries, even with a strong regional
first stage.

    ##            industry1   largest effective
    ## original 0.001434758 0.3041514  6.357700
    ## matched  0.013937016 0.3783653  5.580942
    ## modified 0.777838068 0.7778381  1.637789

    ##           true_var mean_null_var    median error_over_quarter
    ## original  66.04803      66.08514 0.5001812            0.05474
    ## matched   76.21604      76.19928 0.4999399            0.07020
    ## modified 394.70619     394.71968 0.5003075            0.44134

We compare the true score variance with the average of
$\sum_k g_k^2r_k^2$ evaluated at the true effect. The last two columns
give the median IV estimate and the fraction more than 0.25 from the
truth.

### How often do the intervals cover 0.5?

We split the 50,000 pairs of draws among four workers. First we wanted
to make sure we got the same answer taking shortcuts. We ran IV directly
by region and by shock with weights and separately regressed the shocks
on the loading under the null. We checked both standard errors and the
Student statistic on the original draw and five new ones for each
design.

The first column uses the book's default regional IID standard error.
The second uses the shock-level HC0 standard error with an
exposure-weighted intercept. The third compares the null score with a
normal critical value using the square root of $\sum_k g_k^2r_k^2$. The
fourth uses the known score standard deviation $\|r\|$. The fifth uses
the Student test. The last two columns give the fraction of bounded
Student sets and the largest Monte Carlo standard error among the
coverage and boundedness estimates.

    ##              iid shock_hc0 null_normal   known student bounded    max_mcse
    ## original 0.97324   0.89464     0.96142 0.94962 0.95014       1 0.001373034
    ## matched  0.98566   0.88770     0.96030 0.94930 0.94854       1 0.001412025
    ## modified 0.67768   0.93202     0.97788 0.94948 0.94900       1 0.002090140

    ##   fixest    readr
    ## "0.14.2"  "2.2.0"

Only the last two coverage columns use exact Gaussian reference laws in
this design. The null variance calculation uses the known zero shock
mean. We did not run the `ShiftShareSE` package. The results condition
on these particular regional arrays and the specified shock law.
