We check Equations 13--14 in `poisson-iv.qmd` at R book commit
`9068c14`. The examples and the GMM fits extend the book. We use $D$ for
treatment, $Z$ for the excluded instrument and $Y$ for the count.

### Exclusion and rank

Take eight equally likely observations. Within $Z=0$ treatment is
$(0,0,0,1)$. Within $Z=1$ it is $(0,1,1,1)$. We use the following counts
in that order.

  Example           $Z=0$        $Z=1$
  ----------------- ------------ ------------
  Exclusion fails   0, 0, 0, 1   4, 1, 1, 1
  Rank fails        1, 1, 1, 3   3, 1, 1, 1

In the first row all coefficients and the omitted variable are zero. The
mean count is one within each treatment group. Yet $E[Z(Y-1)]=3/8$.
Equation 1 does not condition on the excluded instrument. To derive
Equation 13 we maintain the structural mean after adding that
instrument.

In the second row both arms contribute three counts in each instrument
group. For any candidate slope $a$, set

$$
b(a)=\log\{3(1+\exp(-a))/4\},\qquad C=\log Y-b(a)-aD.
$$

Then $Y=\exp(b(a)+aD+C)$ and $E[\exp(C)\mid Z]=1$. The same observed
distribution supports every slope. We check 201 slopes on $[-10,10]$.
Lean proves the result for every real slope.

For the timing example we toss a fair coin. On heads we get zero for the
earlier normalized outcome and on tails we get two. We always get one
for the later outcome. We use one as the earlier instrument and half the
earlier outcome as the current instrument. For the separate example in
the book on quasi-differencing we let the earlier multiplier be one or
two. Here is what goes wrong in each case.

    ##    excluded  weak_error      lagged     current    weighted
    ##  3.7500e-01  7.7716e-16  0.0000e+00 -5.0000e-01 -5.0000e-01

### Inverting a moment when rank can fail

We ask whether a confidence set from the moment test covers zero even
when the treatment slope is unidentified. We sample 500 independent rows
with replacement from the eight cells. The rank failure design uses the
second row above. The identified design uses $(1,2,1,2)$ in both
instrument groups. The treatment rule and true slope of zero are common
to the two designs. Each of 2,000 paired draws uses seed $170000+k$.

For each draw let $A_i=(2Z_i-1)Y_i(1-D_i)$ and $B_i=(2Z_i-1)Y_iD_i$. We
use the known equal instrument probabilities. The intercept drops out of
the population zero restriction. For $q=\exp(-a)$, we retain all slopes
satisfying

$$
(\bar A+q\bar B)^2\le
\frac{z_{0.975}^2}{n}\bigl(s_A^2+2q s_{AB}+q^2s_B^2\bigr).
$$

We use sample variances with divisor $n-1$. We solve the quadratic
inequality on $q>0$, transform all components to slope units and check
membership at $a=-2,0,2$ against the original test. The columns report
coverage, the frequency of nonempty bounded sets, the frequency of a
unique finite sample root and the frequency of the whole real line.

                    cover   bounded   finite   uninformative
  -------------- -------- --------- -------- ---------------
  Identified       0.9525    1.0000    1.000          0.0000
  Unidentified     0.9470    0.0025    0.503          0.8715

Even with 95% coverage we could have a very wide interval. Around 95% we
get a Monte Carlo standard error of about 0.005 on the coverage itself.
In both designs we have positive variance for the moment at the truth.
In Lean we get pointwise coverage in the limit if the unit scores are
iid with finite positive variance.

### The book's panel

We ask whether the ratio moment and the quasi-difference agree under the
chapter's data-generating process. The original `demo-r` code draws 500
units for five dates with seed 123. The variables $Z,X,V$ are
independent standard normals across dates and units. Write
$C_i=0.6(\bar Z_i+\bar X_i)$ and $A_i=C_i+U_i$ with an independent
standard normal $U_i$. Set

$$
\begin{aligned}
\eta_{it}&=0.8Z_{it}+0.5X_{it}+C_i,\\
D_{it}&=1\{\eta_{it}+V_{it}\ge0\},\\
Y_{it}\mid Z,X,U,V &\sim \mathrm{Poisson}
\bigl(\exp(0.5+0.8D_{it}+0.4X_{it}+A_i+0.2V_{it})\bigr).
\end{aligned}
$$

Use $L_{it}=0.8D_{it}+0.4X_{it}$ and $R_{it}=Y_{it}\exp(-L_{it})$.
Conditional on all $Z,X$ and the unit effect, the mean of each ratio is
$M_i=\exp(0.5+A_i+0.02)$. For adjacent dates $s=t-1$ we compare
$R_{it}-R_{is}$ with $\exp(L_{is})(R_{it}-R_{is})$. The conditional
expectation of the second quantity is

$$
M_i\exp(0.4X_{is})(\exp(0.8)-1)
[\Phi(\eta_{is})-\Phi(\eta_{is}+0.2)].
$$

We get a strictly negative number. Why should it matter which shock we
use? The later one is independent of earlier treatment. We used the
earlier shock itself to select treatment. We averaged both sample
differences and the conditional prediction over 2,000 pairs. We also
picked 100 equally spaced pair indices and did the integral directly
using the difference of two normal densities.

    ##             ratio             quasi       conditional integration_error
    ##     -1.502942e-02     -1.683919e-01     -1.972085e-01      1.110223e-15

### Fitting the slope

We keep all 500 units, including the 13 with zero totals. Within each
unit we center $Z$ and $X$ over time. For either centered weight $w$ we
sum the untreated and treated contributions to $wY\exp(-bX)$ separately
by unit to obtain $A_i$ and $B_i$. At $b=0.4$ the largest discrepancy
between the centered score and the ordered pair sum divided by five was
2.98e-14.

We minimize the squared mean score with $Z$ alone or with both weights
and identity weighting. We report the slope, the unit sandwich standard
error, the minimized loss and the sum of squared mean treated
contributions over the selected moments. The standard errors treat $b$
as known.

              slope         se       loss       mass
  ------ ---------- ---------- ---------- ----------
  Z        0.706728   0.096595   0.000000   18.76100
  Both     0.703898   0.073668   0.000106   28.61351

    ##         lower    upper
    ## [1,] 0.486486 0.879937

The interval inverts the single $Z$ moment. We checked the quadratic
solution against 1,001 direct tests on $[-5,5]$. Replacing each
contribution by its conditional expectation before treatment assignment
gives a two-moment slope of 0.800000. We used the shifted probability
$\Phi(\eta_{it}+0.2)$ to compute that expectation. The sample estimator
uses no fitted treatment model.

### Estimating both slopes

Now let $b$ vary. Write $A,B$ for the untreated and treated sample
moments using centered $Z$, and $C,D$ for those using centered $X$. A
joint zero requires $AD-BC=0$. We solve this scalar equation on
$[-2,2]$, recover $q=-A/B>0$ and verify both original moments. A second
Newton solve on both slopes starts at zero. The last four entries below
give the maximum moment residual, discrepancy between solvers, number of
cells and smallest lower bound on the determinant derivative.

    ##        alpha            x     se_alpha         se_x       moment       newton
    ## 7.063074e-01 3.991004e-01 9.168914e-02 1.636528e-02 1.993211e-15 2.220446e-16
    ##        cells        lower
    ## 2.100000e+01 1.842009e+01

For a cell with center $c$ and radius $h$, a term containing $\exp(-bX)$
changes by at most its absolute magnitude at $c$ times $\exp(h|X|)-1$.
We apply this bound to each moment and derivative, then bound the four
derivative products. Lean proves the algebra and uniqueness under a
positive derivative. The computed bounds use floating point and concern
only the stated range. We use the inverse Jacobian and sample covariance
of the two unit scores for the joint sandwich. Its coverage is outside
the scalar inversion theorem.
