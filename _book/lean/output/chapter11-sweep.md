We check whether the saved forest and the noise scale at each iteration
use the same residuals. The chapter draws five independent uniform
covariates per subject. The treatment probability is
$\operatorname{logit}^{-1}(-0.3+1.5X_2)$. With independent standard
normal error the observed outcome is

$$
Y=0.5X_2+D(1+2X_1)+\varepsilon.
$$

The target is the average of $1+2X_1$ over the 2,000 observed profiles.
We replay the generator and read the 1,000 retained draws after 200
burn-in iterations. We use the same design, seed and prior calibration
as the chapter.

``` r
book <- path.expand("~/projects/books/causal_econometrics_guide")
src <- readLines(file.path(book,"bayesian-causal.qmd"))
i <- which(src=="#| label: dgp")
j <- min(which(seq_along(src)>i & src=="```"))
stopifnot(length(i)==1)
eval(parse(text=src[(i+1):(j-1)]))
```

    ## True ATE = 1.985

``` r
cache <- function(label) {
  file <- Sys.glob(file.path(book,"bayesian-causal_cache/html",
                             paste0(label,"_*.rdx")))
  stopifnot(length(file)==1L)
  e <- new.env()
  invisible(lazyLoad(sub("[.]rdx$","",file),e))
  e
}
gen <- cache("dgp")
fit <- cache("bart-fit")
stopifnot(identical(gen$Y,Y),identical(gen$X,X),identical(gen$D,D),
          identical(fit$X_train,cbind(D=D,X)),all(D %in% 0:1))
model <- fit$bart_fit
S <- nrow(model$yhat.train)
burn <- length(model$sigma)-S
stopifnot(S==1000,burn==200,abs(model$mu-mean(Y))<1e-12,
          all(model$sigma>0),all(is.finite(model$yhat.train)))
```

## Record the draws

We compile BART 2.9.10 in a separate library. The [build
script](../code/bart_noise.R) checks the source archive and inserts a
print statement in `cwbart.cpp`. It records the original chi-square draw
$Q$, the residual sum of squares $R$ and the prior numerator
$\nu\lambda$. Recording does not consume additional random numbers. Each
iteration updates its forest and scale in order.

``` r
source("../code/bart_noise.R")
lib <- noiseLibrary()
stopifnot(!"BART" %in% loadedNamespaces())
library(BART,lib.loc=lib,quietly=TRUE)
stopifnot(as.character(packageVersion("BART"))=="2.9.10")
stopifnot(identical(normalizePath(find.package("BART")),file.path(lib,"BART")))
set.seed(42)
loglines <- capture.output(
  replay <- wbart(x.train=fit$X_train,y.train=Y,ndpost=S,nskip=burn,
                  printevery=1000))
trace <- read.table(text=grep("^noise ",loglines,value=TRUE),
                    col.names=c("label","iteration","rss","q","base"))
stopifnot(identical(trace$iteration,seq_len(S+burn)-1L),
          all(trace$q>0),all(trace$rss>=0))
print(c(scale=max(abs(replay$sigma-model$sigma)),
        fitted=max(abs(replay$yhat.train-model$yhat.train))))
```

    ##  scale fitted
    ##      0      0

``` r
stopifnot(identical(replay$sigma,model$sigma),
          identical(replay$yhat.train,model$yhat.train))
```

## Check the conditioning information

The prior uses the residual standard error from regression on the six
columns of the design, with an intercept. With $\nu=3$ we set
$\nu\lambda=\hat\sigma^2\chi^2_{\nu,0.10}$, where the last factor is a
lower quantile. We compare $\sqrt{(\nu\lambda+R)/Q}$ to the stored
scale. During burn-in we have only the recorded residual sums. After
burn-in we independently recompute them from the cached predictions. As
a check on the timing we also substitute the previous forest.

``` r
nu <- 3
design <- data.frame(fit$X_train,centered=Y-mean(Y))
s0 <- summary(lm(centered ~ .,data=design))$sigma
base <- s0^2*qchisq(1-.90,nu)
keep <- burn+seq_len(S)
R <- rowSums(sweep(model$yhat.train,2,Y,"-")^2)
errors <- c(prior=max(abs(trace$base-base)),
            residuals=max(abs(trace$rss[keep]-R)),
            all_scales=max(abs(sqrt((base+trace$rss)/trace$q)-model$sigma)),
            retained=max(abs(sqrt((base+R)/trace$q[keep])-model$sigma[keep])))
previous <- abs(sqrt((base+R[-S])/trace$q[keep[-1]])-model$sigma[keep[-1]])
print(signif(errors,5))
```

    ##      prior  residuals all_scales   retained
    ## 0.0000e+00 5.9117e-12 0.0000e+00 1.5543e-15

``` r
print(signif(c(base=base,median_previous=median(previous),
               mean_Q=mean(trace$q),target=length(Y)+nu),7))
```

    ##            base median_previous          mean_Q          target
    ##    6.169742e-01    2.864892e-03    2.001571e+03    2.003000e+03

``` r
stopifnot(all(errors<c(1e-12,1e-8,1e-13,1e-12)),median(previous)>1e-5)
```

All 1,200 scales and all 2,000,000 retained fitted values matched the
cache exactly. The scales calculated from the recorded inputs also
agreed exactly. When we recomputed the residual sums from the retained
predictions, the largest absolute error in a scale was below
$1.6\times10^{-15}$. Using the preceding forest instead gave a median
absolute error of 0.00286 over the 999 adjacent pairs.

We threw out the first 200 draws. Should we have thrown out more? All we
checked here was the order of the updates, how we set the prior and the
arithmetic with this seed. In the proof we assume independent draws from
the distributions we specified. We still don’t know how long to run the
burn-in.