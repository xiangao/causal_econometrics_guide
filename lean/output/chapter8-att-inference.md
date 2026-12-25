We check the estimated influence variance and the two fold errors used
in the Lean proof. We use the chapter's 1,000 observations. We draw two
independent binary covariates with probability one half and round two
independent uniform covariates on \[0,4\] and \[0,5\] to three decimals.
Given these covariates we draw treatment and both potential outcomes
independently. Treatment and the control outcome have the logistic
probabilities below. Treatment adds one to the log odds of the outcome.
We observe the potential outcome under the assigned treatment.

``` r
root <- path.expand("~/projects/books/causal_econometrics_guide")
src <- readLines(file.path(root,"nonparametric.qmd"))
chunk <- function(label) {
  start <- which(startsWith(src, paste0("```{r ", label)))[1]
  end <- min(which(seq_along(src) > start & src == "```"))
  parse(text = src[(start + 1):(end - 1)])
}
invisible(capture.output(eval(chunk("npcausal2"))))
cache <- Sys.glob(file.path(root, "nonparametric_cache/html/npcausal10_*.rdx"))
stopifnot(length(cache) == 1, n == 1000,
          as.character(packageVersion("npcausal")) == "0.1.0")
invisible(lazyLoad(sub("[.]rdx$", "", cache)))
stopifnot(nrow(aipw$nuis) == n)
set.seed(1)
fold <- sample(rep(1:2, length.out=n))
truth <- function(w1,w2,w3,w4) {
  p <- plogis(-0.4 + 0.2*w2 + 0.15*w3 + 0.2*w4 + 0.15*w2*w4)
  baseline <- -1 - 0.1*w1 + 0.3*w2 + 0.25*w3 + (0.2 + 0.15*w2)*w4
  list(p=p, control=plogis(baseline), treated=plogis(baseline+1))
}
```

## Population variance

We average over all 80,036,004 covariate profiles. Endpoints get half
the mass of an interior grid value. Write $S$ for the true numerator and
$t=E[A]$. Within each profile, the treated contribution to $E[S^2]$
includes both conditional outcome variance and the squared conditional
effect. The control contribution includes the squared treatment odds.
Since $E[AS]=E[S]=t\theta$, the variance of $(S-A\theta)/t$ is
$(E[S^2]-t\theta^2)/t^2$.

``` r
grid <- function(j) {
  w4 <- (0:5000)/1000
  wt <- c(0.5, rep(1,4999), 0.5)/5000
  rows <- vapply(0:4000, function(i) {
    with(truth(j %% 2, j %/% 2, i/1000, w4), {
      tau <- treated-control
      second <- p*(treated*(1-treated)+tau^2) +
        p^2/(1-p)*control*(1-control)
      c(share=sum(wt*p), first=sum(wt*p*tau), second=sum(wt*second))
    })
  }, numeric(3))
  drop(rows %*% (c(.5, rep(1,3999), .5)/4000))
}
mom <- Reduce("+",parallel::mclapply(0:3, grid, mc.cores=4))/4
treat <- unname(mom["share"])
theta <- unname(mom["first"])/treat
variance <- (unname(mom["second"])-treat*theta^2)/treat^2
stopifnot(treat>0, variance>0, abs(theta-.19619)<.00001)
print(c(share=treat,ATT=theta,variance=variance,reference_se=sqrt(variance/n)))
```

    ##        share          ATT     variance reference_se
    ##   0.65510063   0.19619191   1.04353789   0.03230384

## Standard error

We use the saved predictions from the two folds of `npcausal10`. We
evaluate `att-normalization` and independently compute the mean, the
unnormalized residuals and their centered second moment. We correct the
divisor before taking the square root.

``` r
reported <- eval(chunk("att-normalization"))
q <- aipw$nuis$pi
f <- aipw$nuis$mu0
stopifnot(all(q < 1), mean(A) == .639)
S <- function(q,f) (A-(1-A)*q/(1-q))*(Y-f)
fit <- S(q,f)
est <- mean(fit)/mean(A)
res <- fit-A*est
spread <- (mean(res^2)-mean(res)^2)/mean(A)^2
se <- sqrt(spread/(1-1/n))/sqrt(n)
rebuilt <- c(est, se, est-1.96*se, est+1.96*se)
stopifnot(max(abs(reported-rebuilt))<1e-12, abs(mean(res))<1e-12,
          abs(est-.1824)<.00005, abs(se-.032924)<.000001)
g <- truth(w1,w2,w3,w4)
oracle <- S(g$p,g$control)
centered <- oracle-A*theta
print(reported)
```

    ##        ATT         SE      lower      upper
    ## 0.18237159 0.03292396 0.11784063 0.24690254

``` r
print(c(oracle_spread=mean((centered-mean(centered))^2)/treat^2,
        fitted_spread=spread, bessel_corrected=n*se^2))
```

    ##    oracle_spread    fitted_spread bessel_corrected
    ##         1.094042         1.082903         1.083987

## Validation errors

We reconstruct the random split from the package's first draw after
`set.seed(1)`. For each fold we set the numerator error to zero outside
that fold. Both sums use the full sample size. The loss adds the squared
scaled sum and the mean squared error. We also check the bound on the
error from estimating the centering coefficient.

``` r
delta <- fit-oracle
by_fold <- t(vapply(1:2, function(k) {
  d <- delta*(fold==k)
  c(rows=sum(fold==k), scaled=sum(d)/sqrt(n), mse=mean(d^2),
    loss=(sum(d)^2+sum(d^2))/n)
}, numeric(4)))
stopifnot(abs(sum(by_fold[,"scaled"])-sqrt(n)*mean(delta))<1e-12,
          abs(sum(by_fold[,"mse"])-mean(delta^2))<1e-12,
          mean((res-centered)^2) <= 2*mean(delta^2)+2*(est-theta)^2)
print(by_fold)
```

    ##      rows     scaled        mse       loss
    ## [1,]  500 -0.1127265 0.03439435 0.04710162
    ## [2,]  500  0.2220735 0.01736944 0.06668607

``` r
print(c(residual_mse=mean((res-centered)^2),
        bound=2*mean(delta^2)+2*(est-theta)^2))
```

    ## residual_mse        bound
    ##   0.05206275   0.10390958

We got 0.032924 for the standard error. Dividing the population standard
deviation by the square root of 1,000 we get 0.032304. How much can we
say from the two fold errors in one sample? We can’t tell whether the
conditional training risks converge or how often we cover using this
learner.

## Prediction errors on fresh subjects

We ran the installed two-fold procedure again with the same seed and
order of fits to keep all four ensembles. Before trying new profiles we
made sure we could get back the book’s predictions for everybody we left
out. We used the wrapper only in our local copy of the function.

``` r
Sys.setenv(OMP_NUM_THREADS=1, OPENBLAS_NUM_THREADS=1, R_RANGER_NUM_THREADS=1)
library(SuperLearner)
library(npcausal)
SL.ranger <- SuperLearner::SL.ranger
eval(chunk("npcausal3"))
replay <- npcausal::att
store <- new.env(parent=environment(replay))
store$fits <- list()
store$SuperLearner <- function(...) {
  fit <- SuperLearner::SuperLearner(..., env=parent.frame())
  store$fits[[length(store$fits)+1L]] <- fit
  fit
}
environment(replay) <- store
set.seed(1)
invisible(capture.output(fresh <- replay(y=Y, a=A, x=W, nsplits=2, sl.lib=SL.library)))
stopifnot(length(store$fits)==4)
error <- max(abs(as.matrix(fresh$nuis) - as.matrix(aipw$nuis)))
print(error)
```

    ## [1] 5.551115e-16

``` r
stopifnot(error < 1e-10)
```

Suppose we used these very fits on new people. We drew 20,000 covariate
profiles independently from the same distribution and tried both pairs
of functions on each. We could average over treatment and the binary
control outcome exactly for each profile since the treated outcome drops
out. So the only Monte Carlo error we have here comes from drawing the
new covariates.

We had to supply the verbosity flag that the SuperLearner prediction
method expects since the ranger fit didn’t have it. We asked for
probabilities from the boosted classifier. Then we checked the combined
predictions again on the original validation profiles.

``` r
set.seed(8102)
N <- 20000L
newW <- data.frame(w1=rbinom(N,1,.5), w2=rbinom(N,1,.5),
                   w3=round(runif(N,0,4),3), w4=round(runif(N,0,5),3))
laws <- do.call(truth,newW)
evaluate <- function(k) {
  check <- fold==k
  X <- rbind(W[check,],newW)
  preds <- function(j,saved) {
    learner <- store$fits[[j]]
    components <- learner$fitLibrary
    weights <- learner$coef
    pred <- matrix(0,nrow(X),length(weights))
    for (j0 in which(weights>0)) {
      component <- components[[j0]]
      if (inherits(component,"SL.ranger")) component$verbose <- FALSE
      pred[,j0] <- if (inherits(component,"SL.xgboost")) {
        predict(component$object,newdata=X,type="response")
      } else {
        predict(component,newdata=X,family=learner$family)
      }
    }
    vals <- as.numeric(learner$method$computePred(predY=pred,coef=weights,
                                                  control=learner$control))
    stopifnot(length(vals)==nrow(X), max(abs(head(vals,sum(check))-saved[check]))<1e-9)
    tail(vals,N)
  }
  qhat <- preds(2*k-1,q)
  fhat <- preds(2*k,f)
  p <- laws$p
  m <- laws$control
  floor <- min(1-p,1-qhat)
  stopifnot(floor>0, all(qhat>=0))
  change <- function(a,y) {
    (a-(1-a)*qhat/(1-qhat))*(y-fhat) - (a-(1-a)*p/(1-p))*(y-m)
  }
  d1 <- change(1,0)
  d01 <- change(0,1)
  d00 <- change(0,0)
  bias <- p*d1 + (1-p)*(m*d01+(1-m)*d00)
  second <- p*d1^2 + (1-p)*(m*d01^2+(1-m)*d00^2)
  em <- mean((m-fhat)^2)
  ep <- mean((p-qhat)^2)
  bound <- sqrt(em*ep)/floor
  envelope <- (m-fhat)^2/floor^2 + (p-qhat)^2/(4*floor^3)
  stopifnot(max(abs(bias-(p-qhat)*(m-fhat)/(1-qhat)))<1e-12,
            abs(mean(bias))<=bound, all(second<=envelope+1e-12))
  c(floor=floor, prop_rmse=sqrt(ep), control_rmse=sqrt(em),
    bias=mean(bias), bias_mcse=sd(bias)/sqrt(N), bias_bound=bound,
    second=mean(second), second_mcse=sd(second)/sqrt(N),
    second_bound=mean(envelope))
}
risks <- t(vapply(1:2,evaluate,numeric(9)))
print(round(risks,6))
```

    ##         floor prop_rmse control_rmse      bias bias_mcse bias_bound   second
    ## [1,] 0.105203  0.045424     0.118994 -0.001647  0.000091   0.051378 0.052470
    ## [2,] 0.105203  0.060163     0.092717  0.004920  0.000144   0.053022 0.052979
    ##      second_mcse second_bound
    ## [1,]    0.000358     1.722366
    ## [2,]    0.000507     1.553866

In each fold we took the smallest probability of control we found on the
new profiles looking at both true and fitted probabilities. Give each
profile the same mass and we have the inequalities exactly. Would we get
the same lower bound everywhere in the population or if we trained
again? We don’t know.