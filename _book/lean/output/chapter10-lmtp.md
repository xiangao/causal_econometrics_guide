We check the estimate and standard error for treating everyone twice
versus treating no one. We reconstruct the two training updates and the
validation scores from the installed `lmtp` code. We compare the
resulting interval with the oracle variance in the chapter.

For each of 1,500 independent subjects, $L_1$ is uniform on the unit
interval and $A_1$ is an independent fair coin. With independent
standard normals $Z,E$, the rest of the data follow

$$
L_2=0.25L_1+0.5Z,\qquad
P(A_2=1\mid L_1,A_1,L_2)=\operatorname{logit}^{-1}(0.5-0.2A_1+0.1L_2),
\qquad Y=A_2+L_2+0.3E.
$$

The static policy at level $a$ has mean $a+0.125$. The contrast is one.

## Reproduce the two fits

``` r
library(lmtp)
library(SuperLearner)
library(broom)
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
chunk <- function(label) {
  i <- which(src %in% c(paste0("#| label: ",label),paste0("```{r ",label,"}")))
  stopifnot(length(i)==1)
  j <- min(which(seq_along(src)>i & src=="```"))
  parse(text=src[(i+1):(j-1)])
}
invisible(eval(chunk("lmtp-sim")))
stopifnot(identical(lmtp_data,cached("lmtp-sim")$lmtp_data))
eval(chunk("shift-fn"))
invisible(eval(chunk("lmtp-fit")))
invisible(eval(chunk("lmtp-contrast")))
check <- function(a,b) stopifnot(max(abs(a-b))<1e-9)
for (x in list(list(lmtp_fit,cached("lmtp-fit")$lmtp_fit),
               list(lmtp_one,cached("lmtp-contrast")$lmtp_one))) {
  check(x[[1]]$estimate@x,x[[2]]$estimate@x)
  check(x[[1]]$estimate@eif,x[[2]]$estimate@eif)
  check(x[[1]]$density_ratios,x[[2]]$density_ratios)
}
cat("lmtp",as.character(packageVersion("lmtp")),
    "ife",as.character(packageVersion("ife")),"\n")
```

    ## lmtp 1.5.4 ife 0.2.5

``` r
print(as.data.frame(contrast$estimates),digits=7)
```

    ##      shift       ref  estimate  std.error  conf.low conf.high       p.value
    ## 1 1.108874 0.1168203 0.9920539 0.03465706 0.9241273  1.059981 3.295137e-180

## Recover the training and validation rows

For each subject we store both regressions in each role. We run a local
copy of the installed `estimate_tmle` function with a wrapper around
`fluc`. It records the inputs and outputs of the training update at each
period. The package functions remain unchanged. We use the fitted
density ratios after trimming, the same cumulative products as the
package and its original outcome scale.

``` r
recover <- function(fit,shift,seed) {
  A <- c("A_1","A_2")
  L <- list("L_1","L_2")
  set.seed(seed)
  shifted <- lmtp:::make_shifted(lmtp_data,A,NULL,shift,NULL)
  task <- lmtp:::LmtpTask$new(lmtp_data,shifted,A,"Y",L,NULL,NULL,NULL,
                            Inf,NULL,"continuous",NULL,2,NULL)
  ratio <- fit$density_ratios
  raw <- matrix(NA_real_,N,2)
  for(k in 1:2) {
    idv <- task$folds[[k]]$validation_set
    raw[idv,] <- lmtp:::estimate_density_ratios(
      task,k,"SL.glm",TRUE,lmtp_control(),function(...) NULL)$ratios
  }
  cap <- quantile(raw,lmtp_control()$.trim,names=FALSE)
  check(pmin(raw,cap),ratio)
  stopifnot(min(raw)>=0,max(raw)<=1000)
  caps <- c(raw_max=max(raw),cap=cap,trimmed=sum(raw>cap),
            above_floor_threshold=sum(raw>=999))
  W <- lmtp:::compute_weights(ratio,1,2)
  check(W[,2],ratio[,1]*ratio[,2])
  train <- valid <- matrix(NA_real_,N,3)
  fold <- integer(N)
  evaluate <- lmtp:::estimate_tmle
  capture <- new.env(parent=environment(evaluate))
  environment(evaluate) <- capture
  capture$fluc <- function(y,offset,weights) {
    frame <- parent.frame()
    j <- frame$time
    h <- lmtp:::fluc(y,offset,weights)
    check(weights,W[idx,j])
    u <- task$rescale(lmtp:::update(h,offset))
    train[idx,j+1] <<- task$rescale(y)-u
    if(j==1) train[idx,1] <<- task$rescale(
      lmtp:::update(h,frame$pred_shifted_train[,1]))
    h
  }
  for(k in 1:2) {
    idx <- task$folds[[k]]$training_set
    idv <- task$folds[[k]]$validation_set
    fold[idv] <- k
    out <- evaluate(task,k,W,"SL.glm",lmtp_control(),function(...) NULL)
    check(task$rescale(out$shifted),fit$outcome_reg[idv,])
    valid[idv,1] <- task$rescale(out$shifted[,1])
    valid[idv,2:3] <- task$rescale(out$shifted[,2:3])-
                       task$rescale(out$natural[,1:2])
  }
  stopifnot(all(is.finite(train)),all(is.finite(valid)),all(fold>0))
  training <- W*train[,2:3]
  validation <- W*valid[,2:3]
  row <- valid[,1]+rowSums(validation)
  check(row,fit$estimate@eif)
  check(mean(valid[,1]),fit$estimate@x)
  list(caps=caps,w=W,t=train,v=valid,fold=fold,training=training,
       validation=validation,row=row)
}
both <- parallel::mclapply(0:1,function(a)
  if(a==1) recover(lmtp_one,shift_one,510) else recover(lmtp_fit,shift_zero,511),
  mc.cores=2,mc.set.seed=FALSE)
stopifnot(all(vapply(both,is.list,logical(1))))
zero <- both[[1]]
one <- both[[2]]
print(table(zero$fold,one$fold))
```

    ##
    ##       1   2
    ##   1 363 387
    ##   2 387 363

``` r
print(rbind(never=zero$caps,always=one$caps))
```

    ##         raw_max      cap trimmed above_floor_threshold
    ## never  3.037738 2.968586       3                     0
    ## always 2.347865 2.344590       3                     0

## The estimate and the mean score

Take one policy. Average the validation predictions in column one and we
have the estimate. To get the score we add the two validation residuals
weighted by the first and the cumulative density ratios respectively.
Why would the two calculations differ? We used the training residuals to
fit the fluctuations. We check all four training equations and calculate
the difference for each policy.

``` r
diagnostic <- function(x) {
  train <- rowSums(x$training)
  valid <- rowSums(x$validation)
  byFold <- rowsum(x$training,x$fold)/as.numeric(table(x$fold))
  gap <- mean(x$row)-mean(x$v[,1])
  check(gap,mean(train)+mean(valid-train))
  c(prediction=mean(x$v[,1]),score=mean(x$row),difference=gap,
    train_max=max(abs(byFold)),gap_rms=sqrt(mean((valid-train)^2)))
}
print(signif(rbind(never=diagnostic(zero),always=diagnostic(one)),7))
```

    ##        prediction     score    difference    train_max   gap_rms
    ## never   0.1168203 0.1166454 -0.0001748447 6.527391e-11 0.1142618
    ## always  1.1088740 1.1031420 -0.0057326970 9.043339e-13 0.1146221

``` r
estimate <- mean(one$v[,1])-mean(zero$v[,1])
paired <- one$row-zero$row
se <- sd(paired)/sqrt(N)
ci <- estimate+c(-1,1)*qnorm(.975)*se
check(c(estimate,se,ci),unlist(contrast$estimates[1,
  c("estimate","std.error","conf.low","conf.high")]))
print(round(c(estimate=estimate,mean_score=mean(paired),
              gap_in_se=(mean(paired)-estimate)/se,paired_se=se,
              independent_se=sqrt((var(one$row)+var(zero$row))/N)),7))
```

    ##       estimate     mean_score      gap_in_se      paired_se independent_se
    ##      0.9920539      0.9864961     -0.1603671      0.0346571      0.0346825

## Compare the fitted rows with the oracle

We decompose the difference between the fitted prediction and the oracle
score. Let $b$ denote the prediction, $r$ the pair of residuals, and $w$
their weights. A subscript $T$ denotes training, $V$ denotes validation
and no subscript denotes the oracle. We use $\Delta r=r_T-r$ and
$\Delta w=\widehat w-w$. The identity holds subject by subject.

$$
\begin{aligned}
b_V-(b+w^\top r)
={}& (b_V-b_T) + (b_T-b+w^\top\Delta r)\\
&+\Delta w^\top r+\Delta w^\top\Delta r-\widehat w^\top r_T.
\end{aligned}
$$

We can see where the difference comes from by reading the terms in
order. First we have the difference in predictions across folds. Even
with the oracle weights we can have an imbalance in the regression
errors. This gives us the second term. Third we use the errors in the
weights on the true innovations. Then we have products of errors and
finally a term involving the training residuals.

``` r
decomposeArm <- function(x,a) {
  p <- plogis(.5-.2*A_1+.1*L_2)
  q <- if(a==1) p else 1-p
  w1 <- 2*(A_1==a)
  w <- cbind(w1,w1*(A_2==a)/q)
  b <- a+.25*L_1
  r <- cbind(L_2-.25*L_1,Y-A_2-L_2)
  oracle <- b+rowSums(r*w)
  dr <- x$t[,2:3]-r
  dw <- x$w-w
  parts <- cbind(transfer=x$v[,1]-x$t[,1],
                 balance=x$t[,1]-b+rowSums(w*dr),
                 noise=rowSums(dw*r),first=dw[,1]*dr[,1],
                 path=dw[,2]*dr[,2],target=-rowSums(x$training))
  check(rowSums(parts),x$v[,1]-oracle)
  rms <- function(m) sqrt(colMeans(m^2))
  stopifnot(all(abs(colMeans(dw*dr))<=rms(dw)*rms(dr)+1e-12))
  list(parts=parts,oracle=oracle)
}
on <- decomposeArm(one,1)
off <- decomposeArm(zero,0)
oracle <- on$oracle-off$oracle
parts <- on$parts-off$parts
check(sum(colMeans(parts)),estimate-mean(oracle))
print(signif(colMeans(parts),6))
```

    ##     transfer      balance        noise        first         path       target
    ## -9.38179e-04  9.62835e-04 -5.50219e-04  1.10122e-03  1.20034e-03 -5.26771e-11

``` r
print(round(c(oracle_mean=mean(oracle),fitted_mean=estimate,
              difference=estimate-mean(oracle)),7))
```

    ## oracle_mean fitted_mean  difference
    ##   0.9902779   0.9920539   0.0017760

## Oracle variance

We get one for the first prediction difference. Centering the score
leaves us the intermediate innovation with its sign and the weighted
final error. Given the entire history the latter error averages zero. To
check the moment-generating function we used in the chapter we evaluate
it and also integrate numerically over the baseline covariate and the
normal shock.

``` r
eval(chunk("policy-oracle-uncertainty"))
inv <- function(a) integrate(Vectorize(function(l)
  integrate(function(z) {
    x <- .25*l+.5*z
    eta <- .5-.2*a+.1*x
    dnorm(z)*(1+exp(if(a==1) -eta else eta))
  },-12,12,rel.tol=1e-11)$value),0,1,rel.tol=1e-11)$value
check(c(inv(1),inv(0)),c(mean_inv_q1,mean_inv_q0))
v <- 1+.18*(inv(1)+inv(0))
check(sqrt(v/N),oracle_se)
print(round(c(variance=v,oracle_se=oracle_se,sample_se=sd(oracle)/sqrt(N),
              fitted_se=se),7))
```

    ##  variance oracle_se sample_se fitted_se
    ## 1.7927454 0.0345711 0.0349469 0.0346571

## Repeated samples

Suppose we knew both outcome regressions and the assignment
probabilities. We generate all five variables again in each of 12,000
independent samples. We use the true functions throughout. We check the
sampling variance and see how often we cover one using the sample
standard deviation of the paired oracle scores.

``` r
block <- function(j) {
  set.seed(42000+j)
  replicate(250,{
    l <- runif(N)
    a <- rbinom(N,1,.5)
    x <- rnorm(N,.25*l,.5)
    p <- plogis(.5-.2*a+.1*x)
    b <- rbinom(N,1,p)
    y <- rnorm(N,b+x,.3)
    w <- 2*(a*b/p-(1-a)*(1-b)/(1-p))
    s <- 1+2*(2*a-1)*(x-.25*l)+w*(y-b-x)
    c(mean(s),sd(s)/sqrt(N))
  })
}
sim <- do.call(cbind,parallel::mclapply(1:48,block,mc.cores=6,mc.set.seed=FALSE))
stopifnot(ncol(sim)==12000,all(is.finite(sim)))
coverage <- mean(abs(sim[1,]-1)<=qnorm(.975)*sim[2,])
print(round(c(draws=ncol(sim),mean=mean(sim[1,]),sd=sd(sim[1,]),
              mean_se=mean(sim[2,]),coverage=coverage,
              mc_se=sqrt(coverage*(1-coverage)/ncol(sim))),6))
```

    ##       draws        mean          sd     mean_se    coverage       mc_se
    ## 1.20000e+04 9.99351e-01 3.50200e-02 3.45530e-02 9.47333e-01 2.03900e-03

## Fitted intervals on new samples

We repeat both calls to `lmtp_tmle` on 600 fresh samples of 1,500
subjects. Each draw has fresh seeds for the data and both sets of folds.
We keep the chapter's learners, static policies, fold counts and default
trimming. We record every replicate, including the number of warnings.
We stop if a fit fails. The CSV allows the report to reuse these
results.

``` r
generator <- chunk("lmtp-sim")
neverFit <- chunk("lmtp-fit")
alwaysFit <- chunk("lmtp-contrast")
reseed <- function(code,seed) {
  where <- which(vapply(code,function(z) is.call(z) &&
    identical(z[[1]],as.name("set.seed")),logical(1)))
  stopifnot(length(where)==1L)
  code[[where]] <- substitute(set.seed(s),list(s=seed))
  code
}
simulateFit <- function(j) {
  warnings <- 0L
  withCallingHandlers({
    eval(reseed(generator,300000L+3L*j))
    eval(reseed(neverFit,300001L+3L*j))
    eval(reseed(alwaysFit,300002L+3L*j))
    s <- contrast$estimates
    row <- lmtp_one$estimate@eif-lmtp_fit$estimate@eif
    check(sd(row)/sqrt(N),s$std.error)
    data.frame(draw=j,estimate=s$estimate,se=s$std.error,lo=s$conf.low,
               hi=s$conf.high,mean_score=mean(row),warnings=warnings)
  },warning=function(w) {
    warnings <<- warnings+1L
    invokeRestart("muffleWarning")
  })
}
csv <- "../output/chapter10-lmtp-fits.csv"
if(!file.exists(csv) || Sys.getenv("REBUILD_LMTP")=="yes") {
  draws <- parallel::mclapply(1:600,simulateFit,mc.cores=6,mc.set.seed=FALSE)
  stopifnot(all(vapply(draws,is.data.frame,logical(1))))
  fits <- do.call(rbind,draws)
  stopifnot(all(is.finite(as.matrix(fits))))
  write.csv(fits,csv,row.names=FALSE)
}
fits <- read.csv(csv)
stopifnot(identical(fits$draw,1:600),all(is.finite(as.matrix(fits))))
with(fits,{
  covered <- lo<=1 & 1<=hi
  p <- mean(covered)
  print(round(c(draws=nrow(fits),warnings=sum(warnings),mean=mean(estimate),
                sd=sd(estimate),mean_se=mean(se),count=sum(covered),coverage=p,
                mc_se=sqrt(p*(1-p)/length(covered)),
                gap_rms=sqrt(mean(((estimate-mean_score)/se)^2))),6))
})
```

    ##      draws   warnings       mean         sd    mean_se      count   coverage
    ## 600.000000   0.000000   0.998866   0.034641   0.034928 573.000000   0.955000
    ##      mc_se    gap_rms
    ##   0.008463   0.177809

What if we have to estimate the functions? We covered one in 573 of the
600 samples, or 95.5%, with a Monte Carlo standard error of 0.85
percentage points. On average we reported a standard error of 0.03493.
We got 0.03464 for the standard deviation over samples. Taking the
difference between the fitted contrast and the mean difference in
validation scores in units of the reported standard error, we got 0.178
for its root mean square. We got no warnings in any replication.

For the chapter's sample the largest training residual mean in absolute
value was below $7\times10^{-11}$ across periods, folds and policies.
The fitted estimate was 0.992054. Averaging the paired validation scores
gives 0.986496. The standard error from those scores was 0.034657, close
to the population oracle benchmark of 0.034571.

Did we ever use the lower bound on the classifier denominator in the
original example? We didn’t. We did trim three of the 3,000 ratios for
each policy at the 99.9th percentile afterwards. Now think of increasing
the sample size. Even before trimming we can never get a ratio above
1,000. With our Gaussian design one of the sufficient conditions for
using the untrimmed oracle as an approximation then fails in the limit.
We can see how we do at the sample size in the chapter. We still need a
separate argument for the limiting distribution.