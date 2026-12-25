We measure how a change in the untreated outcome affects the fitted
treatment contrast at fixed partitions and scales. In the chapter, 2,000
people have five independent uniform covariates. Treatment is Bernoulli
with probability $\operatorname{logit}^{-1}(-0.3+1.5X_2)$. The outcome
is $Y=0.5X_2+D(1+2X_1)+\varepsilon$ with independent standard normal
error. We refit the logistic regression on all five covariates and
compare it to the saved propensity scores.

``` r
book <- file.path(path.expand("~"),"projects/books/causal_econometrics_guide")
src <- readLines(file.path(book,"bayesian-causal.qmd"))
chunk <- function(label) {
  i <- which(src==paste("#| label:",label))
  stopifnot(length(i)==1)
  j <- min(which(seq_along(src)>i & src=="```"))
  src[(i+1):(j-1)]
}
cache <- function(label) {
  file <- Sys.glob(file.path(book,"bayesian-causal_cache/html",
                             paste0(label,"_*.rdx")))
  stopifnot(length(file)==1L)
  e <- new.env()
  invisible(lazyLoad(sub("[.]rdx$","",file),e))
  e
}
eval(parse(text=chunk("dgp")))
```

    ## True ATE = 1.985

``` r
eval(parse(text=grep("^(ps_fit|piHat)",chunk("bcf-fit"),value=TRUE)))
stored <- cache("bcf-fit")
gen <- cache("dgp")
stopifnot(identical(Y,gen$Y),identical(X,gen$X),identical(D,gen$D),
          identical(piHat,stored$piHat))
```

We need the trees too. Since we saved only the effects in the chapter we
run the same chain again and ask for the trees. Our
[helper](../code/bcf_trace.R) builds bcf 2.0.2 in a separate library. To
follow the precision update we record the old multiplier, the sum of
squares used to update it, the number of prognostic leaves and the new
multiplier. We make no extra draws to do this. We collect the sampler
output in a separate process.

``` r
source("../code/bcf_trace.R")
lib <- bcfLibrary()
run <- Sys.getenv("BCF_RUN",tempfile("bcf-"))
dir.create(run,showWarnings=FALSE)
run <- normalizePath(run)
input <- file.path(run,"input.rds")
saveRDS(list(Y=Y,D=D,X=X,p=piHat,lib=lib),input,compress=FALSE)
worker <- file.path(run,"fit.R")
writeLines(c(
  'a <- readRDS("input.rds")',
  'set.seed(42)',
  'suppressMessages(library(bcf,lib.loc=a$lib))',
  'stopifnot(normalizePath(find.package("bcf"))==file.path(a$lib,"bcf"))',
  'f <- bcf(y=a$Y,z=a$D,x_control=a$X,x_moderate=a$X,pihat=a$p,',
  '  nburn=200,nsim=1000,n_chains=1,n_threads=2,no_output=FALSE,verbose=FALSE)',
  'saveRDS(f,"results.rds",compress=FALSE)'),worker)
stamp <- file.path(run,"stamp")
key <- c(unname(tools::md5sum(c(input,worker))),readLines(file.path(dirname(lib),"trace-version")))
if (!file.exists(stamp) || !identical(readLines(stamp),key) ||
    !all(file.exists(file.path(run,c("results.rds","con_trees.1.txt",
                                      "mod_trees.1.txt","trace"))))) {
  status <- system(paste("cd",shQuote(run),"&& Rscript fit.R >trace 2>&1"))
  if (status!=0) stop(paste(tail(readLines(file.path(run,"trace")),10),collapse="\n"))
  writeLines(key,stamp)
}
f <- readRDS(file.path(run,"results.rds"))
lines <- grep("^priorTrace ",readLines(file.path(run,"trace"),warn=FALSE),value=TRUE)
tr <- read.table(text=lines,col.names=c("label","old","ss","leaves","delta"))
stopifnot(nrow(tr)==1200L,all(tr$old[-1]==tr$delta[-1200]),f$include_pi=="control")
err <- max(abs(f$tau-stored$bcf_fit$tau))
print(c(max_effect_error=err,mean=mean(f$tau),sd=sd(rowMeans(f$tau))))
```

    ## max_effect_error             mean               sd
    ##     2.264855e-13     1.984258e+00     4.365639e-02

``` r
stopifnot(err<1e-9)
```

## Recover the two designs

Let $U$ and $V$ record the leaf memberships of each observation in 200
prognostic and 50 moderator trees. We read the trees with an
[independent parser](../code/bcf_trees.cpp) and compare the
reconstructed predictions to the package output. The fitted score is
column six of the prognostic design. Write $a,b_0,b_1$ for the sampled
scales and $s$ for the outcome standard deviation. With unscaled leaf
vectors $u,v$ the two reported functions are

$$
\mu=\bar Y+s(aUu+b_0Vv),\qquad
\tau=s(b_1-b_0)Vv.
$$

We freeze partitions, scales, noise variance and prior calibration at
each retained state. Let $l_U,l_V$ be the leaf prior standard
deviations. In noise units, the design for independent standard normal
coefficients is $A=(s/\sigma)[a l_U U,\ \operatorname{diag}(b_D)l_V V]$.
The contrast vector $c$ averages the treated minus untreated loadings in
outcome units. For $w=A(I+A^\top A)^{-1}c/\sigma$, the conditional
Gaussian mean of the contrast is $w^\top(Y-\bar Y)$. We separately
center the baseline, treatment signal and noise. Centering leaves all
three components additive and removes the constant level from the
baseline comparison.

``` r
Rcpp::sourceCpp("../code/bcf_trees.cpp",cacheDir=file.path(run,"compiled"))
u <- readBCF(file.path(run,"con_trees.1.txt"),6L,200L,1000L)
v <- readBCF(file.path(run,"mod_trees.1.txt"),5L,50L,1000L)
parts <- cbind(baseline=.5*X[,2],effect=D*tau,noise=Y0-.5*X[,2])
parts <- sweep(parts,2,colMeans(parts),"-")
xy <- cbind(X,piHat)
s <- f$sdy
truth <- mean(tau)
con <- f$raw_chains[[1]]$con_sd
mod <- f$raw_chains[[1]]$mod_sd
one <- function(i) {
  g <- bcfBasis(u,i,xy)
  h <- bcfBasis(v,i,X)
  a <- f$mu_scale[i]
  b0 <- f$b0[i]
  b1 <- f$b1[i]
  sigma <- f$sigma[i]
  b <- b0+(b1-b0)*D
  Tm <- drop(h$X %*% h$leaf)
  Tc <- drop(g$X %*% g$leaf)
  mu <- f$muy+s*(a*Tc+b0*Tm)
  te <- s*(b1-b0)*Tm
  t <- tr[i+200,]
  S <- sum(g$leaf^2)*200/con^2
  stopifnot(ncol(g$X)==t$leaves,all(rowSums(g$X)==200),
            all(rowSums(h$X)==50),t$delta>0)
  lU <- con/sqrt(t$delta*200)
  lV <- mod/sqrt(50)
  A <- cbind((a*lU)*g$X,(b*lV)*h$X)*(s/sigma)
  cbar <- c(rep(0,ncol(g$X)),s*(b1-b0)*lV*colMeans(h$X))
  G <- crossprod(A)
  diag(G) <- diag(G)+1
  L <- chol(G)
  solveG <- function(z) backsolve(L,forwardsolve(t(L),z))
  q <- solveG(cbar)
  w <- drop(A %*% q)/sigma
  contrib <- drop(crossprod(parts,w))
  direct <- sum(cbar*solveG(crossprod(A,(Y-f$muy)/sigma)))
  c(mu_err=max(abs(mu-f$mu[i,])),tau_err=max(abs(te-f$tau[i,])),
    fit_err=max(abs(mu+D*te-f$yhat[i,])),scale_err=abs(t$ss-t$old*S),
    solve_err=max(abs(G%*%q-cbar)),decomp_err=abs(direct-sum(contrib)),
    prop_splits=g$splits[6],splits=sum(g$splits),baseline=unname(contrib[1]),
    effect_gap=unname(contrib[2])-truth,noise=unname(contrib[3]),
    conditional=direct,delta_ratio=(1+S)/(1+t$ss))
}
ans <- parallel::mclapply(seq_len(1000),one,mc.cores=6,mc.set.seed=FALSE)
stopifnot(all(vapply(ans,is.numeric,logical(1))))
tab <- do.call(rbind,ans)
stopifnot(all(is.finite(tab)))
print(signif(apply(tab[,1:6],2,max),4))
```

    ##     mu_err    tau_err    fit_err  scale_err  solve_err decomp_err
    ##  1.581e-13  1.537e-13  1.366e-13  9.663e-13  6.661e-16  1.155e-14

``` r
print(c(with_score=sum(tab[,"prop_splits"]>0),score=sum(tab[,"prop_splits"]),
        total=sum(tab[,"splits"])))
```

    ## with_score      score      total
    ##       1000      44126     289159

``` r
print(round(rbind(mean=colMeans(tab[,9:13]),
                  apply(tab[,9:13],2,quantile,c(.025,.5,.975))),7))
```

    ##        baseline effect_gap      noise conditional delta_ratio
    ## mean  0.0030799 -0.0038838 -0.0017877    1.982680   1.0017004
    ## 2.5%  0.0014834 -0.0097470 -0.0077204    1.975332   0.8231393
    ## 50%   0.0030240 -0.0034232 -0.0021026    1.982647   0.9946861
    ## 97.5% 0.0051067  0.0006642  0.0042512    1.990009   1.1948657

``` r
print(c(positive=sum(tab[,"baseline"]>0),
        nonzero=sum(abs(tab[,"baseline"])>1e-8),
        scale_diff=sum(abs(tab[,"delta_ratio"]-1)>1e-8)))
```

    ##   positive    nonzero scale_diff
    ##       1000       1000       1000

``` r
stopifnot(max(tab[,1:6])<1e-8)
```

The rerun agreed with the two million cached effects within
$2.3\times10^{-13}$. All 1,000 prognostic forests used the score. It
accounted for 44,126 of the 289,159 internal splits. The mean
contribution of the centered baseline to the conditional estimate was
0.00308. The contribution was positive in every state. Across the same
states the centered treatment signal contributed 0.00388 less than the
true sample effect, and observed noise contributed −0.00179 on average.
These are conditional calculations on the same data that selected the
partitions and scales. They do not estimate repeated-sample bias. The
conditional means also differ from individual sampled contrasts.

## A score split with exact treatment fractions

Here is a case where we can work out the answer without drawing
anything. Say we treat two of six people in one stratum and four of six
in the other. We can tell the strata apart by the score alone. Let the
outcome signal be constant within a stratum and give everybody a
treatment effect of zero. We have one prognostic coefficient for each
stratum and one moderator coefficient for everybody. We give the
coefficients independent standard normal priors and set the noise
variance to one. To average over the noise we just use the true
conditional mean, keeping the design fixed.

``` r
d <- c(1,1,0,0,0,0,1,1,1,1,0,0)
e <- rep(c(1/3,2/3),each=6)
B <- cbind(e<.5,e>=.5)*1
y <- rep(c(-1,1),each=6)
calc <- function(x,change) {
  A <- cbind(B,x)
  change*solve(diag(3)+crossprod(A),crossprod(A,y))[3]
}
check <- c(direct=calc(d,1),symmetric=calc(2*d-1,2),centered=calc(d-e,1))
print(check)
```

    ##        direct     symmetric      centered
    ##  6.896552e-02  9.638554e-02 -3.460435e-17

``` r
stopifnot(max(abs(check-c(2/29,8/83,0)))<1e-14)
```

Add up the treatment residuals in either leaf. We get zero. This is why
we get rid of the shift by centering. Now add trees. If we want every
moderator coefficient to be unaffected by any linear combination of the
prognostic columns, we need balance wherever a prognostic leaf
intersects a moderator leaf. We can put the score in as a predictor and
still have imbalance there.

## The prognostic precision multiplier

We check the hierarchy with $\delta\sim\operatorname{Gamma}(1/2,1/2)$
and independent prognostic leaf parameters
$u_j\mid\delta\sim N(0,v/\delta)$, where $v=2^2/200$ in standardized
outcome units. Conditional on the $k$ leaves and $S=\sum_j u_j^2/v$, the
shape is $(1+k)/2$ and the rate is $(1+S)/2$. The [package
source](https://raw.githubusercontent.com/cran/bcf/2.0.2/src/bcf_clean_overpar.cpp)
divides by the current variance, which produces the rate
$(1+\delta_{\rm old} S)/2$. We compared the recorded sum to
$\delta_{\rm old}S$ using the serialized leaves. The largest discrepancy
was below $10^{-12}$. The ratio of the two precision draws with a common
unit-rate Gamma variate is `(1+S)/(1+old*S)`. Its middle 95% across the
1,000 states was 0.823 to 1.195.

We changed just the variance in the denominator in a second temporary
build. For each of three seeds we run both versions with the chapter’s
200 burn-in iterations and 1,000 saved iterations. We compare the mean
and standard deviation of the effect and the average precision
multiplier. We also take the root mean square difference between the two
fitted effect surfaces for the same seed. We run one chain per
independent process with one worker.

``` r
source("../code/bcf_chains.R")
base <- bcfLibrary(TRUE)
chains <- compareChains(run,lib,base)
z <- chains$runs
summaries <- t(vapply(z,function(q)
  c(ate=mean(q$ate),sd=sd(q$ate),delta=mean(q$delta),
    ess_delta=unname(coda::effectiveSize(q$delta))),numeric(4)))
print(cbind(chains$grid,round(summaries,5)),row.names=FALSE)
```

    ##  initial  method     ate      sd   delta ess_delta
    ##       42 package 1.98426 0.04366 1.00703 436.47407
    ##       43 package 1.98362 0.04855 1.00615 824.48944
    ##       44 package 1.97983 0.04716 1.01373 610.93984
    ##       42    base 1.98011 0.04481 6.35111  20.58878
    ##       43    base 1.98194 0.04686 2.88544   2.90976
    ##       44    base 1.98236 0.04584 0.46509   8.99241

``` r
gap <- vapply(1:3,function(i)
  sqrt(mean((z[[i]]$surface-z[[i+3]]$surface)^2)),numeric(1))
print(signif(gap,5))
```

    ## [1] 0.093007 0.047147 0.092093

``` r
stopifnot(max(abs(z[[1]]$ate-rowMeans(f$tau)))<1e-8,
          max(abs(z[[1]]$delta-tr$delta[201:1200]))<1e-8)
```

We get a change of less than 0.005 in absolute value in the mean effect
whichever pair we look at. We wouldn’t have guessed this looking at the
average multipliers with the base variance. They range from 0.47 to
6.35. We wouldn’t conclude from these short chains that we have
convergence or that we know how big the change would be at stationarity.
Also we have only checked one transition. This leaves open the question
of what happens in the other transitions.