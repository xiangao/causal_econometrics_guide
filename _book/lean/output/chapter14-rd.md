We check the local fits for Equations 9--11 in `iv-rdd.qmd`. We rerun
chunks `rdd1` through `rdd7` and compare all four estimates, bandwidth
pairs, counts and confidence intervals with the chapter cache. We then
reconstruct the estimates and standard errors from the data at those
bandwidths. We take the selection rule as given.

### Which observations enter the interval?

We center the score at its cutoff and use triangular weights. No
retained score equals the cutoff. Write $a$ for the right minus left
intercept weights. On each side we subtract the weighted second moment
of the score under the local linear intercept weights times the
quadratic coefficient weights from the pilot fit. The signed difference
gives $r$. The column `outside` counts observations outside the local
linear bandwidth with nonzero corrected weight. The last column sums the
absolute corrected weights.

    ## [1] '4.0.0'

    ##                    h          b
    ## GPA        0.3917878  0.5933355
    ## Senate    17.7543972 28.0280872
    ## Mortgages  2.6115382  5.3706609
    ## Stage      2.6115382  2.6115382

    ##           left right pilot outside   sumabs
    ## GPA         99    93   281      89 4.018441
    ## Senate     360   323   902     219 3.749184
    ## Mortgages 6911  6756 23575    9908 4.653393
    ## Stage     6911  6756 13667       0 7.000000

We residualize the controls and responses on each local line. We fit
common control coefficients by weighted least squares on these
residuals. We apply both sets of weights to the adjusted outcomes. For
the variance we use the three nearest neighbors on the same side,
including all ties. This uses the joint residuals for the mortgage
outcome and treatment. We check the estimates, standard errors and
robust limits against `rdrobust` to absolute tolerance $10^{-6}$.

    ##                 raw corrected   SE_raw SE_robust     lower     upper
    ## GPA        2.030249  2.040925 0.294379  0.360841  1.333690  2.748159
    ## Senate     7.414131  7.506502 1.458716  1.741258  4.093699 10.919306
    ## Mortgages  2.368439  6.511521 4.968075  5.761289 -4.780397 17.803440
    ## Stage     -0.010235 -0.002475 0.020536  0.033163 -0.067473  0.062522

### What does the fuzzy correction estimate?

Let $y,w$ denote the conventional jumps. Write $d_y,d_w$ for their
changes under correction. The software reports $y/w+(d_y-(y/w)d_w)/w$.
The separate first stage in the chapter fixes $h$ and defaults to $b=h$.
This changes the pilot. We use the joint fit for both jumps below.

    ##                         [,1]         [,2]
    ## conventional     -0.02424202 -0.010235443
    ## joint_correction -0.02301568  0.008187080
    ## separate_stage            NA -0.002475043

    ##             linearized ratio_after_correction
    ##               6.511521              -2.811220

    ##                      y    treatment
    ## y         3.432401e-04 2.600265e-05
    ## treatment 2.600265e-05 4.217306e-04

    ##                      y   treatment
    ## y         0.0004627544 3.45453e-05
    ## treatment 0.0000345453 5.66586e-04

For a proposed effect $t$, we compare $(y-tw)^2$ with
$z^2(V_{yy}-2tV_{yw}+t^2V_{ww})$, where $z$ is the standard normal
97.5th percentile. We subtract the right side to get $At^2-2Bt+C$. If
$A<0$ and $AC-B^2\ge 0$, every real value passes. The second row uses
the two corrected jumps and their joint covariance. These are
diagnostics. We have no exact Gaussian law for the fitted binary
contrasts.

    ##                         A             B             C  AC_minus_B2 all_real
    ## conventional -0.001515297  0.0001482397 -0.0007308672 1.085505e-06        1
    ## corrected    -0.002109488 -0.0003211356 -0.0012479304 2.529367e-06        1

Would a thousand people with the same score help with rank? I need just
one. Fit a line on each side with common calendar-quarter dummies. Drop
the jump column. If rank falls we can estimate the jump. Repeating rows
won’t remove a linear dependence.

    ##      per_side columns rank without_jump
    ## [1,]        2       7    4            4
    ## [2,]        3       7    6            6
    ## [3,]        4       7    6            6
    ## [4,]        5       7    7            6
    ## [5,]       12       7    7            6

### How much does the standard error matter?

We hold the 1,000 realized GPA scores $X$ fixed. We generate fresh
outcomes $Y=10+1.5X+2\,1\{X>3\}+\varepsilon$ with independent standard
normal errors. We ask how often a nominal 95% interval covers 2. We
compare the known standard deviation, the uncorrected standard error and
the corrected standard error at the same corrected center. We use the
chapter's two bandwidths as fixed constants for these new draws. In the
last row we reselect both bandwidths and refit the entire procedure on
each draw. All four rows use the same 2,000 draws. The final column
gives the Monte Carlo standard error of coverage.

    ## $n
    ## [1] 2000
    ##
    ## $s
    ## [1] 0.38444
    ##
    ## $expected_nn
    ## [1] 0.147798
    ##
    ## $simulated_nn
    ## [1] 0.147374
    ##
    ## $comparison
    ##                   mean       sd  mean_se coverage       mcse
    ## known          1.99657 0.384305 0.384440   0.9465 0.00503304
    ## uncorrected_se 1.99657 0.384305 0.308232   0.8705 0.00750953
    ## corrected_se   1.99657 0.384305 0.380823   0.9400 0.00531170
    ## reselected     1.99899 0.448296 0.406763   0.9310 0.00566882
    ##
    ## $bandwidths
    ##        h                b
    ##  Min.   :0.1582   Min.   :0.3071
    ##  1st Qu.:0.2951   1st Qu.:0.4654
    ##  Median :0.3369   Median :0.5284
    ##  Mean   :0.3426   Mean   :0.5424
    ##  3rd Qu.:0.3907   3rd Qu.:0.6206
    ##  Max.   :0.5123   Max.   :0.7829

In working out the expected nearest-neighbor variance I have to include
the squared differences in means among the neighbors. I compare the
answer with the average I get by squaring each corrected standard error
first. Only for the row where I know the scale am I claiming exact 95%
coverage over repetitions of this design. For the other rows I give
numerical checks.