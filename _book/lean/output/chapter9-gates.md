Suppose we knew exactly how to rank people by their effects. We’d still
have to estimate where to cut to get five equal groups in the
population. How much would that matter for the standard errors of the
five averages and of the difference between the top and bottom? We get
back the fitted table in the R book and then try repeated sampling with
the true ranking.

The chapter draws 5,000 independent subjects with five independent
uniform covariates on $[0,1]$. Treatment is Bernoulli with log odds
$-0.3+1.5X_2$. We observe $Y=0.5X_2+D\tau+\varepsilon$, with
$\tau=1+2X_1$ and independent standard normal noise. The population
quintile means of $\tau$ run from 1.2 to 2.8 in steps of 0.4. We target
those groups throughout.

## Reconstruct the scores

We rerun the data generator and check the cached observations. The
forest predicts the effect, the propensity and the overall outcome mean.
We compare the resulting augmented score with the package score. We also
compute the score $S$ from the generating regressions.

``` r
library(grf)
book <- path.expand("~/projects/books/causal_econometrics_guide")
cached <- function(label) {
  file <- Sys.glob(file.path(book,"heterogeneous-effects_cache/html",paste0(label,"_*.rdx")))
  stopifnot(length(file)==1L)
  env <- new.env()
  invisible(lazyLoad(sub("[.]rdx$","",file),env))
  env
}
sample9 <- cached("dgp")
cf <- cached("causal-forest")$cf
cl <- cached("clan")
X <- sample9$X
n <- nrow(X)
D <- sample9$D
Y <- sample9$Y
src <- readLines(file.path(book,"heterogeneous-effects.qmd"))
start <- which(src=="#| label: dgp")
stopifnot(length(start)==1)
end <- min(which(seq_along(src)>start & src=="```"))
replay <- new.env()
invisible(capture.output(eval(parse(text=src[(start+1):(end-1)]),replay)))
stopifnot(n==5000,ncol(X)==5,identical(X,replay$X),identical(D,replay$D),
          identical(Y,replay$Y),all(cf$X.orig==X),all(cf$Y.orig==Y),
          all(cf$W.orig==D),length(cf$clusters)==0,
          all(grf:::observation_weights(cf)==1/n))
a <- predict(cf,num.threads=4)$predictions
q <- as.vector(cf$W.hat)
m <- as.vector(cf$Y.hat)
s <- a + (D-q)/(q*(1-q))*(Y-m-a*(D-q))
f <- m-q*a
g <- m+(1-q)*a
dr <- g-f+D*(Y-g)/q-(1-D)*(Y-f)/(1-q)
stopifnot(all(q>0 & q<1),max(abs(s-dr))<1e-12,
          max(abs(s-get_scores(cf)))<1e-12)
tau <- replay$tau
p <- replay$ps
S <- tau+(D-p)/(p*(1-p))*(Y-.5*X[,2]-D*tau)
cat("grf", as.character(packageVersion("grf")), "\n")
```

    ## grf 2.6.1

## Check all five groups

For each cumulative group let $J_i$ indicate membership. We use
$J_i s_i+\hat c(\bar J-J_i)$ with cutoff $\hat c$. The second term
averages to zero. We subtract adjacent columns and divide by the
population share 0.2. The point estimate divides the sum of scores in
each bin by its actual count. In this example all counts are equal. The
standard error for the difference uses paired rows.

``` r
probs <- (0:5)/5
theta <- seq(1.2,2.8,.4)
target <- c(theta,1.6)
labels <- c(paste0("Q",1:5),"Q5-Q1")
center <- function(x) sweep(x,2,colMeans(x),"-")
multiply <- function(x,b) sweep(x,2,b,"*")
bins <- function(x) 5*(x[,2:6]-x[,1:5])
with_gap <- function(x) cbind(x,x[,5]-x[,1])
row_se <- function(x) apply(x,2,sd)/sqrt(nrow(x))
estimate <- function(rank,y) {
  cuts <- unname(quantile(rank,probs,type=7))
  group <- cut(rank,cuts,include.lowest=TRUE,labels=FALSE)
  J <- outer(group,0:5,"<=")*1
  total <- J*y-multiply(center(J),cuts)
  rows <- with_gap(bins(total))
  est <- drop(crossprod(outer(group,1:5,"==")*1,y))/tabulate(group,5)
  fixed <- vapply(split(y,group),function(x) sd(x)/sqrt(length(x)),numeric(1))
  list(group=group,J=J,cuts=cuts,total=total,rows=rows,
       est=unname(c(est,est[5]-est[1])),
       fixed=unname(c(fixed,sqrt(sum(fixed[c(1,5)]^2)))),adjusted=row_se(rows))
}
fit <- estimate(a,s)
oracle <- estimate(tau,S)
table9 <- with(cl$clan_df,cbind(est.estimate,se.std.err,lo,hi))
rebuild <- with(fit,cbind(est,fixed,est-1.96*fixed,est+1.96*fixed))[1:5,]
stopifnot(all(fit$group==cl$quintile),all(tabulate(fit$group)==1000),
          max(abs(table9-rebuild))<1e-12,
          max(abs(cl$clan-rebuild[,1:2]))<1e-12,
          max(abs(colMeans(fit$rows)-fit$est))<1e-12)
print(round(data.frame(row.names=labels,target,fitted=fit$est,
                       fixed=fit$fixed,adjusted=fit$adjusted,
                       oracle=oracle$est,oracle_SE=oracle$adjusted),6))
```

    ##       target   fitted    fixed adjusted   oracle oracle_SE
    ## Q1       1.2 1.271927 0.069203 0.069218 1.204890  0.066741
    ## Q2       1.6 1.496864 0.068244 0.070233 1.549290  0.068885
    ## Q3       2.0 2.113987 0.064870 0.065407 2.118740  0.063777
    ## Q4       2.4 2.275698 0.069539 0.070219 2.254204  0.070866
    ## Q5       2.8 2.818736 0.067675 0.068159 2.849402  0.066985
    ## Q5-Q1    1.6 1.546809 0.096794 0.097091 1.644512  0.094468

``` r
print(round(c(cov_Q1_Q5=cov(fit$rows[,1],fit$rows[,5])/n,
              lower=fit$est[6]-1.96*fit$adjusted[6],
              upper=fit$est[6]+1.96*fit$adjusted[6]),7))
```

    ## cov_Q1_Q5     lower     upper
    ## 0.0000051 1.3565107 1.7371070

We took the first five fixed standard errors from the chapter. For
comparison we squared the two extreme ones, added them and took the
square root for the sixth. We give the adjusted interval to show the
calculation. For coverage with the forest we fitted we’d need more
assumptions on the errors in the scores and on the ranking.

## Separate the errors

Let $I$ denote membership under a true population cutoff $c$. We check
the exact difference between the fitted row and $IS+c(p-I)$ for each
subject. Here $p$ denotes a cumulative population share. A change in
membership contributes $(J-I)(\tau-c)$ and $(J-I)(S-\tau)$. The first
term is small near the cutoff. The second depends on the association
between the ranking errors and the score noise.

``` r
cuts <- 1+2*probs
I <- outer(tau,cuts,"<=")*1
J <- fit$J
base <- I*S-multiply(sweep(I,2,probs,"-"),cuts)
parts <- list(score=J*(s-S),
              signal=(J-I)*sweep(outer(tau,rep(1,6)),2,cuts,"-"),
              noise=(J-I)*(S-tau),
              cutoff=-multiply(center(J),fit$cuts-cuts)+
                matrix(rep(cuts*(colMeans(J)-probs),each=n),n))
stopifnot(max(abs(fit$total-base-Reduce("+",parts)))<1e-12)
contrib <- sapply(parts,function(x) colMeans(with_gap(bins(x))))
reference <- colMeans(with_gap(bins(base)))
stopifnot(max(abs(reference+rowSums(contrib)-fit$est))<1e-12)
print(rbind(cutoff=cuts,fitted=round(fit$cuts,5),changed=colSums(J!=I)))
```

    ##            [,1]      [,2]     [,3]      [,4]      [,5]    [,6]
    ## cutoff  1.00000   1.40000  1.80000   2.20000   2.60000 3.00000
    ## fitted  1.00916   1.35794  1.90131   2.16198   2.52431 3.13695
    ## changed 0.00000 268.00000 70.00000 289.00000 156.00000 0.00000

``` r
print(round(data.frame(row.names=labels,reference,contrib),6))
```

    ##       reference     score    signal     noise cutoff
    ## Q1     1.201308 -0.007805  0.023370  0.055055      0
    ## Q2     1.555798 -0.006589 -0.022191 -0.030155      0
    ## Q3     2.119120 -0.002066  0.023607 -0.026674      0
    ## Q4     2.240836  0.022007 -0.016365  0.029219      0
    ## Q5     2.859464 -0.004862 -0.008421 -0.027445      0
    ## Q5-Q1  1.658156  0.002944 -0.031791 -0.082500      0

## Population variances

The conditional variance of $S-\tau$ is $1/e+1/(1-e)$ given the
covariates, where $e$ is the true propensity. This depends only on
$X_2$, independent of the ranking. Within each quintile the true effect
has variance $0.4^2/12$. The fixed-group variance on the $\sqrt n$ scale
is five times the sum of these two contributions, averaging over $X_2$.

At both boundaries the coefficient on the centered cumulative indicator
is $-1$. At shares $a\le b$ the two indicators have covariance $a(1-b)$.
For the difference of the extreme groups the two interior coefficients
are $1$ and $-1$. The fixed contributions are uncorrelated because the
groups are disjoint. Each integrates to zero on its own group, where
both boundary indicators are constant.

``` r
noise <- integrate(function(x) {
  e <- plogis(-.3+1.5*x)
  1/e+1/(1-e)
},0,1)$value
extra <- function(a,b,u,v) u^2*a*(1-a)+v^2*b*(1-b)+2*u*v*a*(1-b)
delta <- c(extra(probs[1:5],probs[2:6],-1,-1),extra(.2,.8,1,-1))
stopifnot(max(abs(delta-c(.16,.64,.8,.64,.16,.24)))<1e-12)
mult <- c(rep(5,5),10)
v0 <- mult*(noise+.4^2/12)
v1 <- mult*.4^2/12
print(round(data.frame(row.names=labels,v0,delta,adjusted=v0+delta,
                       fixed_SE=sqrt(v0/n),adjusted_SE=sqrt((v0+delta)/n)),6))
```

    ##             v0 delta adjusted fixed_SE adjusted_SE
    ## Q1    22.15988  0.16 22.31988 0.066573    0.066813
    ## Q2    22.15988  0.64 22.79988 0.066573    0.067528
    ## Q3    22.15988  0.80 22.95988 0.066573    0.067764
    ## Q4    22.15988  0.64 22.79988 0.066573    0.067528
    ## Q5    22.15988  0.16 22.31988 0.066573    0.066813
    ## Q5-Q1 44.31976  0.24 44.55976 0.094149    0.094403

## Coverage under the true ranking

We drew just the two covariates we needed, treatment and the independent
outcome noise for 5,000 people 6,000 times. Each time we ordered people
by the true effect and found the type 7 quantiles again. We tried both
the oracle augmented score and the true effect itself. With the latter
we can see what the estimated cutoffs do without any outcome noise. To
check our shortcut we split the variance into variation within and
between the five groups and got back the answers using all the rows
above.

``` r
flags <- outer(1:5,0:5,"<=")*1
M <- n/5
summarize_draw <- function(y,cuts) {
  Y <- matrix(y,M,5)
  est <- colMeans(Y)
  within <- colSums(center(Y)^2)
  within <- c(within,sum(within[c(1,5)]))
  between <- with_gap(bins(flags*est-multiply(center(flags),cuts)))
  fixed <- sqrt(within/((M-1)*M))
  adjusted <- sqrt((25*within+M*colSums(center(between)^2))/(n*(n-1)))
  cbind(est=c(est,est[5]-est[1]),fixed,adjusted)
}
for (x in list(cbind(a,s),cbind(tau,S),cbind(tau,tau))) {
  ref <- estimate(x[,1],x[,2])
  quick <- summarize_draw(x[order(x[,1]),2],ref$cuts)
  stopifnot(max(abs(quick-cbind(ref$est,ref$fixed,ref$adjusted)))<1e-12)
}
one <- function() {
  t <- sort(1+2*runif(n),method="radix")
  cuts <- quantile(t,probs,type=7,names=FALSE)
  e <- plogis(-.3+1.5*runif(n))
  d <- rbinom(n,1,e)
  y <- t+(d-e)*rnorm(n)/(e*(1-e))
  rbind(summarize_draw(y,cuts),summarize_draw(t,cuts))
}
runs <- parallel::mclapply(1:6,function(i) {
  set.seed(20261212+i)
  replicate(1000,one())
},mc.cores=6,mc.set.seed=FALSE)
all_draws <- array(unlist(runs),c(12,3,6000))
err <- all_draws[,1,]-rep(target,2)
fixed <- abs(err)<=1.96*all_draws[,2,]
adjusted <- abs(err)<=1.96*all_draws[,3,]
v <- c(v0,v1)+rep(delta,2)
results <- data.frame(score=rep(c("S","tau"),each=6),group=rep(labels,2),
               theory=sqrt(v/n),empirical=apply(err,1,sd),
               fixed_limit=2*pnorm(1.96*sqrt(c(v0,v1)/v))-1,
               fixed=rowMeans(fixed),adjusted=rowMeans(adjusted),
               paired_MCSE=apply(adjusted-fixed,1,sd)/sqrt(ncol(err)))
print(results,digits=4,row.names=FALSE)
```

    ##  score group   theory empirical fixed_limit  fixed adjusted paired_MCSE
    ##      S    Q1 0.066813  0.066687      0.9492 0.9507   0.9517   0.0004081
    ##      S    Q2 0.067528  0.066894      0.9467 0.9477   0.9510   0.0007442
    ##      S    Q3 0.067764  0.067805      0.9458 0.9452   0.9503   0.0009256
    ##      S    Q4 0.067528  0.068038      0.9467 0.9432   0.9468   0.0007804
    ##      S    Q5 0.066813  0.065816      0.9492 0.9547   0.9553   0.0003332
    ##      S Q5-Q1 0.094403  0.095047      0.9494 0.9452   0.9460   0.0003726
    ##    tau    Q1 0.006733  0.006667      0.7122 0.7145   0.9547   0.0055154
    ##    tau    Q2 0.011888  0.011874      0.4528 0.4482   0.9498   0.0064555
    ##    tau    Q3 0.013166  0.013262      0.4133 0.4110   0.9460   0.0064397
    ##    tau    Q4 0.011888  0.011846      0.4528 0.4550   0.9492   0.0064551
    ##    tau    Q5 0.006733  0.006696      0.7122 0.7192   0.9473   0.0054181
    ##    tau Q5-Q1 0.008641  0.008614      0.7585 0.7552   0.9495   0.0051087

``` r
stopifnot(all(is.finite(err)),max(abs(results$empirical/results$theory-1))<.06)
```

Look at the middle group. We got 94.52% coverage with the oracle
augmented score treating the groups as fixed and 95.03% with the
adjustment. The paired Monte Carlo standard error of the change was 0.09
percentage points. Now put in the true effect itself. We got 41.10% and
94.60%. We left out exactly the same amount of variance both times. It
makes much more difference when there is little noise within a group.

For the extreme-group difference the additional variance is $0.24/n$.
The two individual boundary contributions sum to $0.32/n$. Subtracting
twice the shared covariance gives the smaller value. For the oracle
augmented score this changes the population standard error from 0.09415
to 0.09440 at $n=5000$. These repetitions use no fitted learners.
