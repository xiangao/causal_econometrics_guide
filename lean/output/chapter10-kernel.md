For dose 6 we get 7.6 and for dose 2 we get 4.4 from the response
function below. So we know what the interval should cover. We use the
fitted GPS and outcome model from the R book and estimate the error
variance separately.

The chapter draws 2,000 independent subjects. The baseline covariates
$X_1,X_2$, the dose innovation $\nu$ and the outcome error $\varepsilon$
are independent standard normals.

$$
D=2+0.5(X_1+X_2)+\nu,\qquad
\mu(d)=1+2d-0.15d^2,\qquad
Y=\mu(D)+0.3(X_1-X_2)+\varepsilon.
$$

We first reproduce the seeded data. We then hold the observed doses and
covariates fixed and draw fresh outcome errors. Our target is
$\mu(6)-\mu(2)=3.20$. The empirical baseline term is the same at both
doses.

## Reproduce the chapter

To make sure we are doing the same problem we ran the chapter code up to
the plot, skipping the plot itself. We used the same generator, GPS
regression and normalized estimator and checked every point on the grid
against the cache. The chunk on conditional uncertainty gives us another
way of getting the weights.

``` r
library(dplyr)
book <- path.expand("~/projects/books/causal_econometrics_guide")
src <- readLines(file.path(book,"continuous-treatments.qmd"))
cached <- function(label) {
  f <- Sys.glob(file.path(book,"continuous-treatments_cache/html",
                          paste0(label,"_*.rdx")))
  stopifnot(length(f)==1)
  e <- new.env()
  invisible(lazyLoad(sub("[.]rdx$","",f),e))
  e
}
run <- function(label,stopAt="```") {
  i <- which(src %in% c(paste0("#| label: ",label),paste0("```{r ",label,"}")))
  stopifnot(length(i)==1)
  j <- min(which(seq_along(src)>i & startsWith(src,stopAt)))
  eval(parse(text=src[(i+1):(j-1)]), envir=parent.frame())
  invisible(NULL)
}
run("dgp")
```

    ## Treatment range: [-1.82, 6.39]
    ## True mu(d=2) = 4.40, mu(d=4) = 6.60, mu(d=6) = 7.60

``` r
run("gps")
```

    ## Weight summary: min=0.039, mean=0.947, max=4.390

``` r
run("drf","ggplot(")
run("conditional-dose-uncertainty")
original <- cached("dgp")
for (v in c("D","X1","X2","Y")) stopifnot(identical(df[[v]],original[[v]]))
stopifnot(max(abs(gps-cached("gps")$gps))<1e-12,
          max(abs(dr_dose-cached("drf")$dr_dose))<1e-10)
```

## Check the estimator

Write $X$ for the outcome design and $P$ for projection onto its
columns. At each dose we compute the prediction weights $a_d$ and the
kernel weights $k_d$, normalized to sum to one. The regression residuals
give the second term below.

$$
\widehat\mu(d)=a_d^\top Y + k_d^\top (I-P)Y
             = [a_d+(I-P)k_d]^\top Y.
$$

``` r
stopifnot(qr(design)$rank==7,nrow(design)==2000L)
grid <- function(f) vapply(ds,f,numeric(n))
K <- grid(function(d) {
  w <- dnorm(df$D-d,sd=.5)/gps
  w/sum(w)
})
Targ <- vapply(ds,function(d)
  colMeans(model.matrix(formula(mu_fit),transform(df,D=d))),numeric(7))
A <- design %*% solve(crossprod(design),Targ)
U <- qr.resid(qr(design),K)
W <- A+U
errors <- c(estimate=max(abs(drop(crossprod(W,Y))-dr_dose)),
            weights=max(abs(W-grid(dose_weights))),
            target=max(abs(crossprod(design,W)-Targ)),
            orthogonality=max(abs(crossprod(A,U))),
            center=max(abs(drop(crossprod(W,conditional_mean))-
                             true_mu(ds)-.3*mean(X1-X2))))
stopifnot(length(ds)==21, all(errors<1e-10))
print(signif(errors,3))
```

    ##      estimate       weights        target orthogonality        center
    ##      1.43e-12      0.00e+00      1.44e-12      2.50e-16      1.53e-12

The largest error across 21 doses was below $2\times 10^{-12}$ for every
check.

## Estimate the variance

Use differences between doses 6 and 2 for each of $a,k,u,w$, where
$u=(I-P)k$ and $w=a+u$. If $u$ is nonzero, the ordinary residual sum of
squares contains $(u^\top Y)^2/\|u\|^2$. The same $u^\top Y$ enters the
point estimate. We add $k$ to the variance regression and keep the
original estimate. Write $P_+$ for projection onto the columns of this
enlarged design.

$$
\|(I-P)Y\|^2=\|(I-P_+)Y\|^2+\frac{(u^\top Y)^2}{\|u\|^2},\qquad
\widehat{\mathrm{se}}=\|w\|\frac{\|(I-P_+)Y\|}{\sqrt{n-8}}.
$$

``` r
diff62 <- function(M) drop(M[,ds==6]-M[,ds==2])
a <- diff62(A)
k <- diff62(K)
u <- diff62(U)
w <- diff62(W)
aug <- cbind(design,k)
fit <- lm.fit(aug,Y)
nu <- fit$df.residual
truth <- true_mu(6)-true_mu(2)
theta <- dr_estimate(6)-dr_estimate(2)
ss <- function(x) sum(x^2)
increment <- sum(u*Y)^2/ss(u)
stopifnot(nu==1992,fit$rank==8,
          max(abs(w-delta_w),abs(theta-sum(w*Y)),abs(theta-contrast_62),
              abs(ss(residuals(mu_fit))-ss(fit$residuals)-increment),
              abs(sum(w*conditional_mean)-truth))<1e-9)
se <- sqrt(ss(w)*ss(fit$residuals)/nu)
q <- qt(.975,nu)
print(round(c(truth=truth,estimate=theta,known_sd=sd_62,
              correction_share=ss(u)/ss(w),removed_SS=increment,
              residual_df=nu,se=se,lower=theta-q*se,upper=theta+q*se),6))
```

    ##            truth         estimate         known_sd correction_share
    ##         3.200000         3.507220         0.519251         0.767020
    ##       removed_SS      residual_df               se            lower
    ##         0.000039      1992.000000         0.514700         2.497812
    ##            upper
    ##         4.516627

The correction accounts for 76.7% of the conditional variance of the
contrast. In this draw its realized value was small. The fitted
difference was 3.507, with an estimated standard error of 0.515. Using
1,992 residual degrees of freedom gives the 95% interval
$[2.498,4.517]$.

## Check conditional coverage

What varies from sample to sample? Just the outcome errors. For each of
12,000 independent draws of the error vector we fit the original outcome
regression again, take the paired difference and do the variance
regression with the extra column. We also compare the two calculations
of the estimate. Even if the coverage is exactly 95% we should see some
variation in the fraction covered. Its standard deviation is about
0.002.

``` r
replicateBlock <- function(j) {
  set.seed(81000L+j)
  B <- 250L
  y <- conditional_mean + matrix(rnorm(n*B),n,B)
  fit0 <- lm.fit(design,y)
  fit1 <- lm.fit(aug,y)
  est <- drop(crossprod(diff62(Targ),fit0$coefficients)+
                crossprod(k,fit0$residuals))
  stopifnot(max(abs(est-drop(crossprod(w,y))))<1e-9)
  err <- sqrt(ss(w)*colSums(fit1$residuals^2)/nu)
  cbind(estimate=est,se=err,t=(est-truth)/err)
}
parts <- parallel::mclapply(1:48,replicateBlock,mc.cores=6,mc.set.seed=FALSE)
stopifnot(all(vapply(parts,is.matrix,logical(1))))
res <- do.call(rbind,parts)
cover <- mean(abs(res[,"t"])<=q)
stopifnot(nrow(res)==12000,all(is.finite(res)))
print(round(c(draws=nrow(res),mean=mean(res[,1]),sd=sd(res[,1]),
              mean_se=mean(res[,2]),coverage=cover,
              mc_se=sqrt(cover*(1-cover)/nrow(res))),5))
```

    ##       draws        mean          sd     mean_se    coverage       mc_se
    ## 12000.00000     3.19999     0.52027     0.51927     0.95067     0.00198

We got 3.200 on average. The estimates varied about as much as we would
have guessed from the standard errors, 0.520 for the standard deviation
compared to 0.519 for the average standard error. We got 95.07% coverage
with a Monte Carlo standard error of 0.20 percentage points.

The simulation checks the implementation. The coverage proof uses the
Gaussian model and the independence of the outcome errors from the
design. The critical value comes from R's `qt`. Lean gives the reference
law as a ratio of independent normal draws. It does not certify the
numerical quantile routine. The interval covers a prespecified contrast
under the stated outcome model. It does not account for selecting doses
after inspecting outcomes or for misspecifying the conditional mean.
