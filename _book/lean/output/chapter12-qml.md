We check the estimation paragraph following Equations 14 and 15 in
`did.qmd` at book commit `9068c14`. We use [Botosaru and Liu (2025),
Section 3](https://arxiv.org/pdf/2509.13698). Their Equation 6 allows
the mean of the latent coefficients to vary with the baseline. Theorem
3.2 concerns their truncated leave-one-out estimator in Equation 8. The
local packages fit a common Gaussian prior and use a linear update. We
examine the consequences for both steps.

## Four dates

Say we changed the distribution of the impacts. We’d like to know if it
matters that we changed its shape or that we left out a variable in the
conditional mean. We draw independent units with standard normal
baselines and have everybody adopt at date 3. For dates 1 through 4,

$$
Y_t=0.4Y_{t-1}+\alpha+D_t+U_t,\qquad
D=(0,0,\delta_0,0.5\delta_0+\varepsilon).
$$

The intercept is $\alpha=aY_0+\xi$. The independent centered Gaussian
variables $\xi,U_1,\ldots,U_4$ have variance $11/14$. The independent
Gaussian innovation $\varepsilon$ has variance $11/28$. The initial
increment is $\delta_0=1+B$. The centered type $B$ is independent of all
previous draws and takes values $-1,1$ with equal probabilities. For the
Gaussian comparison we replace $B$ with a standard normal. We first take
$a=0$ and then set $a=0.6$ in the binary design.

We install the unmodified R package in a temporary library. The
calculations use [R](../code/did_qml.R) and [Julia](../code/did_qml.jl)
with one BLAS thread. We record both source revisions.

``` r
source("../code/did_qml.R")
root <- path.expand("~/projects/software")
rp <- file.path(root,"tvhte")
jp <- file.path(root,"TVHTE.jl")
revision <- function(path) {
  stopifnot(length(system2("git",c("-C",path,"status","--porcelain"),stdout=TRUE))==0)
  system2("git",c("-C",path,"rev-parse","HEAD"),stdout=TRUE)
}
stopifnot(revision(rp)=="49320b7b931156441a90bdad9d501e80e6408d4a",
          revision(jp)=="165d01a42f1a889c33654fdd488a2416d93a1ccc")
lib <- tempfile()
dir.create(lib)
status <- system2(file.path(R.home("bin"),"R"),
    c("CMD","INSTALL",paste0("--library=",lib),rp),stdout=TRUE,stderr=TRUE)
stopifnot(is.null(attr(status,"status")))
library(tvhte,lib.loc=lib)
print(c(R.version.string,system2("julia","--version",stdout=TRUE),
        tvhte=revision(rp),TVHTE.jl=revision(jp)))
```

    ##
    ##             "R version 4.6.2 (2026-10-29)"
    ##
    ##                     "julia version 1.12.5"
    ##                                      tvhte
    ## "49320b7b931156441a90bdad9d501e80e6408d4a"
    ##                                   TVHTE.jl
    ## "165d01a42f1a889c33654fdd488a2416d93a1ccc"

## Known moments

We remove the true lag, $aY_0$ and the mean increment from each outcome.
With $b=(0,0,1,1/2)'$, the resulting vector $Z$ has mean $bB$ given type
and covariance

$$
V=\frac{11}{14}\{\operatorname{diag}(1,1,1,3/2)+\mathbf{1}\mathbf{1}'\}.
$$

Solving $Vw=b$ gives $w=(-4,-4,10,2)'/11$ with $w'b=1$. Thus $S=w'Z$ has
unit conditional variance and mean $B$. The [precision
calculation](../oracle-clt/ProfileInference/QMLFour.lean) factors each
conditional density into a common factor and the standard Gaussian
kernel at $S-B$. The Gaussian rule predicts $B$ by $S/2$. The binary
posterior mean is $\tanh(S)$. We integrate squared loss under the binary
law and separately integrate posterior variance. The normalized excess
uses $N$ in place of $N^\epsilon$ at $\epsilon=1$.

``` r
print(round(risk_check(),8))
```

    ##     affine     oracle      ratio normalized
    ## 0.50000000 0.44959951 1.11210086 0.03476856

Would we get the same risk with the leave-one-out estimator? We haven’t
tried it here. We used a particular prior and loss to calculate risk for
the initial increment.

## A missing baseline term

At the true slope, a common-prior model can absorb $a^2$ into the
intercept variance to match the marginal covariance. With all other
parameters held at these values we evaluate twice the expected negative
log likelihood, dropping the constant, for changes in the lag
coefficient. We construct the expected residual second moment from the
loadings on the independent inputs. We omit the numerical ridge in the
population calculation. The [exact
derivative](../oracle-clt/ProfileInference/QMLShift.lean) when $a=0.6$
is $-22737/50525$.

``` r
contrast <- function(a) {
  f <- function(slope) population_fit(a,slope)
  c(slope=(f(.4001)-f(.3999))/.0002, change=f(.41)-f(.4))
}
value <- rbind(independent=contrast(0),dependent=contrast(.6))
stopifnot(max(abs(value[,1]-c(0,-22737/50525)))<1e-9,
          value[1,2]>0,value[2,2]<0)
print(value)
```

    ##                  slope       change
    ## independent  0.0000000  0.000529209
    ## dependent   -0.4500148 -0.003992792

Suppose we just changed the shape of the impact distribution. We would
get the same second moments. What we left out here was the dependence of
the intercept on the baseline. Now even with all the shock variances
positive we can improve the fit in the population by increasing the lag
coefficient a little.

## Fitting the packages

We use common draws across the three designs. We reconstruct the
marginal moments from primitive loadings and calculate the likelihood by
regressing each outcome on preceding outcomes. We solve for all
posterior coefficients directly. These checks include the packages'
diagonal ridge of $10^{-10}$. We check each individual intercept,
initial increment and entire event path. Numerical agreement tests the
formulas at returned parameters.

``` r
jobs <- parallel::mclapply(1:3,function(i)
  estimate_panel(5000,329,binary=i!=2,baseline=if (i==3) .6 else 0),
  mc.cores=3,mc.set.seed=FALSE)
names(jobs) <- c("binary","Gaussian","dependent")
stopifnot(all(vapply(jobs,is.list,logical(1))))
print(round(sapply(jobs,function(x) c(x$par,x$loss)),6))
```

    ##                        binary      Gaussian     dependent
    ## rho_Y                0.427048      0.429305      0.942294
    ## rho_delta            0.462677      0.459510     -0.097543
    ## sigma_U2             0.809413      0.811995      1.364154
    ## sigma_eps2           0.337992      0.334723      0.000103
    ## mu_alpha             0.015408      0.015780      0.019327
    ## mu_delta0            1.051159      1.064298      1.041176
    ## sigma_alpha2         0.783809      0.779912      0.025306
    ## sigma_delta0_2       0.998932      0.974665      1.073730
    ## cov_alpha_delta     -0.031894     -0.030314     -0.164839
    ## loglik          -32601.328717 -32575.414522 -32736.986670
    ## fitted               0.504931      0.494855      0.617087
    ## known                0.502788      0.492747      0.502788
    ## oracle               0.456544      0.492747      0.456544

``` r
print(signif(sapply(jobs,"[[","error"),3))
```

    ##             binary Gaussian dependent
    ## whitening 1.33e-15 4.44e-16  2.22e-16
    ## loglik    0.00e+00 0.00e+00  3.64e-12
    ## posterior 1.33e-15 2.66e-15  2.89e-15

Here `fitted` uses the estimated common prior. Both `known` and `oracle`
remove the actual baseline dependence before prediction. The `known`
predictor uses the true moments with Gaussian shrinkage. The `oracle`
predictor uses the true prior. In the dependent panel the comparison
includes a change in the baseline specification.

Should it matter whether we divide the negative log likelihood by the
number of units? On any given sample we would rank the parameter values
in exactly the same order. But we change the gradient and the line
search. We tried the Julia package on the binary panel and on the first
500 rows. Then in a separate Julia module we did the division,
multiplying back on output. We compare this fit with both the default R
fit and an R fit with tighter convergence and finite-difference
tolerances.

``` r
x <- jobs$binary
ports <- julia_fit(x$panel,jp)
```

    ## Full original objective stopped with AssertionError("isfinite(phi_c) && isfinite(dphi_c)")

``` r
tight <- refit(x$panel)
print(signif(sapply(Filter(Negate(is.null),ports),"[[","error"),3))
```

    ##             subset  average
    ## whitening 2.22e-16 7.74e-16
    ## loglik    4.55e-13 0.00e+00
    ## posterior 1.33e-15 1.78e-15

``` r
compare <- function(r,j) c(parameters=max(abs(r$par[1:9]-j$par[1:9])),
  loglik=unname(abs(r$par[10]-j$par[10])),posterior=max(abs(r$predicted-j$predicted)))
print(signif(rbind(default=compare(x,ports$average),
                   tighter=compare(tight,ports$average)),5))
```

    ##         parameters     loglik  posterior
    ## default 1.3905e-03 1.4135e-03 5.0375e-03
    ## tighter 1.3155e-06 3.6598e-09 4.8819e-06

On the whole panel we couldn’t get the original Julia call to work. The
line search encountered a nonfinite value or derivative. Its 500-row fit
and the 5,000-row fit with average loss both converge. The reported
differences use the average-loss fit on all 5,000 rows. Scaling changes
the absolute stopping rule as well as the line search. Neither the R nor
the Julia convergence flag certifies a global maximum.

## Repeated fits

We check in-sample prediction under the binary prior with $a=0$. We draw
40 independent panels at each sample size, fit each by default R BFGS
and average squared errors over units within panel. We report the Monte
Carlo standard error of the paired difference between the fitted and
oracle risks across panels. We check the independent likelihood and
posterior reconstruction in every repetition. The repeated fits
illustrate performance at these sample sizes. The sample comparisons
cannot establish a limit.

``` r
grid <- expand.grid(n=c(500,5000),run=1:40)
out <- parallel::mclapply(seq_len(nrow(grid)),function(i) {
  fit <- estimate_panel(grid$n[i],78000+i)
  c(fit$par[1:2],fit$loss)
},mc.cores=5,mc.set.seed=FALSE)
stopifnot(all(vapply(out,is.numeric,logical(1))))
results <- do.call(rbind,out)
summarize <- function(n) {
  z <- results[grid$n==n,]
  gap <- z[,"fitted"]-z[,"oracle"]
  c(colMeans(z),gap=mean(gap),MCSE=sd(gap)/sqrt(length(gap)))
}
print(round(rbind(n500=summarize(500),n5000=summarize(5000)),6))
```

    ##          rho_Y rho_delta   fitted    known   oracle      gap     MCSE
    ## n500  0.404764  0.494695 0.515771 0.503381 0.449696 0.066076 0.003149
    ## n5000 0.399945  0.502437 0.500701 0.499862 0.448328 0.052373 0.000667

At 5,000 units we come close on average to both persistence coefficients
we put in. Yet we still have about the same difference in risk as when
we knew the moments. We can get the common parameters right and still do
worse than we need to in predicting with the wrong prior. To apply the
uniform risk theorem in the paper we would have to change estimators and
make additional assumptions.