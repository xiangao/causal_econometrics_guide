We check the Gaussian fit following Equations 14 and 15 of `did.qmd` at
R book commit `9068c14`. The local `tvhte` code reports inverse-Hessian
standard errors. We ask which of the nine standard errors still estimate
the sampling scale under a binary impact distribution. We use the
sandwich form in [Botosaru and Liu (2025), Theorem
3.1](https://arxiv.org/pdf/2509.13698#page=16). The [Lean
argument](../oracle-clt/ProfileInference/ScorePanel.lean) gives
sufficient conditions for scalar contrasts in a smooth
finite-dimensional model.

## Design

Would we get different standard errors at the very same estimates? Use
the [four-date panel](../code/did_qml.R) with 5,000 independent units,
standard normal baselines and everybody adopting at date 3. For each
unit we have

$$
Y_t=rY_{t-1}+\alpha+D_t+U_t,\qquad
D=(0,0,\delta_0,d\delta_0+\varepsilon),\qquad \delta_0=1+Z.
$$

We set $r=0.4$ and $d=0.5$. The centered Gaussian intercept and each
$U_t$ have variance $11/14$. The Gaussian innovation $\varepsilon$ is
centered with variance $11/28$. All inputs are independent. In each pair
we use a standard normal draw for $Z$ and its sign for the binary
comparison. Other draws are identical. Both designs have the same first
two moments. The fourth moment falls from 3 to 1.

We estimate both persistence parameters, the two innovation variances
`u` and `e`, the intercept and impact means `alpha` and `impact`, their
variances `a` and `v` and their correlation `cor`. We use inverse
hyperbolic tangents for persistence and correlation and logs for
variances. We report standard errors on the original scales.

``` r
source("../code/did_qml.R")
source("../code/did_sandwich.R")
rp <- path.expand("~/projects/software/tvhte")
rev <- system2("git",c("-C",rp,"rev-parse","HEAD"),stdout=TRUE)
stopifnot(rev=="49320b7b931156441a90bdad9d501e80e6408d4a",
          length(system2("git",c("-C",rp,"status","--porcelain"),stdout=TRUE))==0)
lib <- tempfile()
dir.create(lib)
log_install <- system2(file.path(R.home("bin"),"R"),
    c("CMD","INSTALL",paste0("--library=",lib),rp),stdout=TRUE,stderr=TRUE)
stopifnot(is.null(attr(log_install,"status")))
library(tvhte,lib.loc=lib)
print(c(R.version.string,TMB=as.character(packageVersion("TMB")),tvhte=rev))
```

    ##
    ##             "R version 4.6.2 (2026-10-29)"
    ##                                        TMB
    ##                                   "1.9.23"
    ##                                      tvhte
    ## "49320b7b931156441a90bdad9d501e80e6408d4a"

``` r
build_ad("../code/did_sandwich.cpp")
```

    ## using C++ compiler: 'x86_64-linux-gnu-g++ (Ubuntu 13.3.0-6ubuntu2~24.04.2) 13.3.0'

## Population calculation

Write $x=(1,Y_0,\ldots,Y_4)'$. The [likelihood
code](../code/did_sandwich.cpp) forms the four conditional residuals
$Rx$ in levels and factors their covariance as $LL'$. With $M=E[xx']$,
the mean negative log likelihood is

$$
\ell(p,M)=\operatorname{tr}(Q(p) M),\qquad
Q=\tfrac12 R'L^{-T}L^{-1}R+
\left(2\log(2\pi)+\sum_t\log L_{tt}\right)e_1 e_1'.
$$

We use reverse-mode automatic differentiation in TMB. The parameter
block of the Hessian gives $H$. The mixed derivatives in $p$ and $M$
give the coefficient matrices $Q_j$ for the individual scores
$s_j=x'Q_j x$. Thus the [R calculations](../code/did_sandwich.R) recover
all individual scores from one differentiated objective. We check that
their average equals its gradient on every fit.

Write $x=m+Bz$ in terms of the eight independent standardized inputs.
Define $C_j=B'Q_jB$, $b_j=2B'Q_jm$ and $q_j=(C_j)_{33}$. Input 3 is the
centered impact. For Gaussian inputs, pairing the terms in the score
product gives

$$
J_{ij}=\operatorname{Cov}(s_i,s_j)=
2\operatorname{tr}(C_i C_j)+b_i'b_j.
$$

When only the fourth moment of the centered impact changes among moments
up to order four, the score covariance changes by $(E[Z^4]-3)qq'$. We
check $J=H$ in the Gaussian design and $q=-He_8$ at the population
parameters. At $v=1$ a unit change in $v$ also has derivative one on its
log scale. The binary sandwich is therefore $H^{-1}-2e_8e_8'$ before the
delta method. All nuisance parameters are estimated jointly. The [formal
comparison](../oracle-clt/ProfileInference/ScoreAdjustment.lean) derives
the change in contrast variance assuming a differentiable path of
population roots. It does not require a Gaussian information equality.

``` r
pop <- population_ad(tape())
print(pop$error)
```

    ##        score     gaussian       column       binary
    ## 6.425274e-16 6.217249e-15 2.411266e-16 2.771117e-13

``` r
print(round(pop$sd,5))
```

    ##        gaussian  binary
    ## r       0.86533 0.86533
    ## d       1.43288 1.43288
    ## u       1.29521 1.29521
    ## e       2.46623 2.46623
    ## alpha   1.08202 1.08202
    ## impact  1.47335 1.47335
    ## a       2.18968 2.18968
    ## v       3.48093 3.18070
    ## cor     2.02006 2.02006

``` r
ratio <- pop$sd["v","gaussian"]/pop$sd["v","binary"]
print(c(ratio=ratio,limiting_coverage=2*pnorm(qnorm(.975)*ratio)-1))
```

    ##             ratio limiting_coverage
    ##         1.0943902         0.9680444

The entries are standard deviations multiplied by $\sqrt n$. The model
interval for the binary impact variance is too wide. For the two
persistence parameters the leading variance is unchanged. This
conclusion uses the independent additive impact, its vanishing third
moment and the unrestricted impact variance.

## Package comparison

We fit one binary panel with the unmodified package and a tighter BFGS
tolerance. At its fitted parameters we use the same $10^{-10}$ diagonal
addition as the package. The errors below compare the full log
likelihood, the raw covariance matrix and the nine transformed standard
errors. We also report the largest absolute component of the average
score.

``` r
print(check_package(four_dates(5000,41001)))
```

    ## $error
    ##       loglik         vcov           se
    ## 1.091394e-11 2.699006e-09 2.741832e-08
    ##
    ## $score
    ## [1] 2.844417e-07
    ##
    ## $se
    ##                      tvhte      model   sandwich
    ## rho_Y           0.01242690 0.01242688 0.01266132
    ## rho_delta       0.01982829 0.01982829 0.02013925
    ## sigma_U2        0.01850460 0.01850460 0.01877211
    ## sigma_eps2      0.03482254 0.03482254 0.03557121
    ## mu_alpha        0.01542280 0.01542280 0.01544128
    ## mu_delta0       0.02099080 0.02099080 0.02097333
    ## sigma_alpha2    0.03229871 0.03229868 0.03443441
    ## sigma_delta0_2  0.04960817 0.04960817 0.04578575
    ## cor_alpha_delta 0.02755642 0.02755643 0.02776426

## Paired simulation

We used the same start for both designs, no penalty, an analytic
gradient and Newton steps to refine the likelihood fit. Each time we
check convergence, the mean score and positive definiteness of the
fitted Hessian. We used five processes with one BLAS thread each. Here
we compare variance formulas at the same fit. We haven’t measured the
default optimizer’s stopping error.

We compare the empirical standard deviation with mean model and sandwich
standard errors, all multiplied by $\sqrt n$. The last three columns
give 95 percent coverage for each interval and the Monte Carlo standard
error of their paired coverage difference. Seeds run from 41001 through
43000.

``` r
results <- replications(5000,2000)
```

    ## Largest absolute mean score 9.947856e-12

``` r
print(lapply(results,round,4))
```

    ## $gaussian
    ##            sd  model robust coverM coverR  gapSE
    ## r      0.8549 0.8655 0.8653 0.9520 0.9515 0.0013
    ## d      1.4298 1.4338 1.4342 0.9475 0.9485 0.0010
    ## u      1.3074 1.2961 1.2956 0.9470 0.9460 0.0014
    ## e      2.4676 2.4678 2.4683 0.9515 0.9520 0.0013
    ## alpha  1.0751 1.0816 1.0817 0.9495 0.9500 0.0005
    ## impact 1.4961 1.4738 1.4738 0.9500 0.9500 0.0000
    ## a      2.1759 2.1885 2.1885 0.9510 0.9525 0.0009
    ## v      3.4463 3.4833 3.4848 0.9535 0.9545 0.0012
    ## cor    2.0569 2.0236 2.0237 0.9460 0.9465 0.0013
    ##
    ## $binary
    ##            sd  model robust coverM coverR  gapSE
    ## r      0.8587 0.8655 0.8653 0.9465 0.9465 0.0012
    ## d      1.4268 1.4340 1.4345 0.9485 0.9475 0.0010
    ## u      1.3061 1.2961 1.2957 0.9480 0.9480 0.0017
    ## e      2.4663 2.4678 2.4685 0.9520 0.9530 0.0010
    ## alpha  1.0757 1.0816 1.0816 0.9500 0.9495 0.0005
    ## impact 1.4898 1.4737 1.4736 0.9455 0.9455 0.0007
    ## a      2.1753 2.1885 2.1884 0.9495 0.9500 0.0017
    ## v      3.1793 3.4830 3.1838 0.9690 0.9515 0.0029
    ## cor    2.0502 2.0241 2.0244 0.9475 0.9475 0.0010

With binary impacts, the empirical scale for the impact variance was
3.179. The average model scale was 3.483 and the average sandwich scale
was 3.184. Model coverage exceeded sandwich coverage by 1.75 percentage
points, with paired Monte Carlo standard error 0.29 percentage points.
Under Gaussian impacts that difference was $-0.10$ percentage points.
For either persistence parameter the absolute difference was at most
0.10 percentage points in both designs. The fourth-moment calculation
explains why the discrepancy concentrates in one parameter.
