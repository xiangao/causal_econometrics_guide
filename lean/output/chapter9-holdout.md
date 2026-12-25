Suppose we used the same two policy trees on new people. How often would
we cover the gains and the effects for the groups we got by ranking
people? We keep the rules, cutoffs and nuisance fits fixed and want the
answers for these particular fits. To compare how we learn the rules
from different training samples we’d have to change the experiment.

The chapter draws 5,000 independent subjects. Five independent uniform
covariates lie in $[0,1]$. Given the covariates, treatment is Bernoulli
with probability $p=\operatorname{logit}^{-1}(-0.3+1.5X_2)$. The outcome
is $0.5X_2 + D(1+2X_1)+\varepsilon$ with independent standard normal
noise. Treatment costs two outcome units.

## The original split

We checked the saved data and action scores and reproduced the split.
Remember we used all 5,000 observations in fitting the forest. We took
the difference in gains for each person so we kept the covariance.

``` r
library(policytree)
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
old <- cached("policy-tree")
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
          max(abs(s-get_scores(cf,num.threads=5)))<1e-12)
print(vapply(c("grf","policytree"),function(k) as.character(packageVersion(k)),
             character(1)))
```

    ##        grf policytree
    ##    "2.6.1"    "1.2.5"

``` r
set.seed(99)
learn <- sample(n,n %/% 2)
hold <- setdiff(seq_len(n),learn)
N <- length(hold)
cost <- 2
stopifnot(identical(learn,old$learn),identical(hold,old$hold),
          length(intersect(learn,hold))==0,N==2500,
          max(abs(old$Gamma[,2]-old$Gamma[,1]+cost-s))<1e-12)
gains <- function(first,second,score) {
  a <- (first==1)*(cost-score)
  b <- (second==1)*(cost-score)
  stopifnot(max(abs(a-b-((first==2)-(second==2))*(score-cost)))<1e-12)
  cbind(shallow=a,deep=b,difference=a-b)
}
stats <- function(rows) {
  est <- colMeans(rows)
  se <- apply(rows,2,sd)/sqrt(nrow(rows))
  cbind(est,se,lo=est-1.96*se,hi=est+1.96*se)
}
old_rows <- gains(predict(old$tree1,X[hold,]),predict(old$tree,X[hold,]),s[hold])
stopifnot(max(abs(old_rows[,1]-old$g1))<1e-12,
          max(abs(old_rows[,2]-old$gain))<1e-12)
print(round(stats(old_rows)[,1:2],6))
```

    ##                 est       se
    ## shallow    0.242748 0.029628
    ## deep       0.211900 0.031898
    ## difference 0.030848 0.014837

## Learn on 2,500 rows

This time we kept the split but fitted the 2,000 trees in the causal
forest on just the learning sample. We used the out-of-bag action scores
to train the policy trees. We took the four internal quintile cutoffs of
the out-of-bag effect predictions and kept them fixed. What if a new
prediction fell outside the range we had? We let the two outside groups
go all the way to infinity in either direction.

``` r
set.seed(16)
train <- causal_forest(X[learn,],Y[learn],D[learn],num.trees=2000,num.threads=5)
stopifnot(all(train$X.orig==X[learn,]),all(train$Y.orig==Y[learn]),
          all(train$W.orig==D[learn]))
gamma <- double_robust_scores(train,num.threads=5)
stopifnot(max(abs(gamma[,2]-gamma[,1]-get_scores(train,num.threads=5)))<1e-12)
gamma[,2] <- gamma[,2]-cost
tree1 <- policy_tree(X[learn,],gamma,depth=1)
tree2 <- policy_tree(X[learn,],gamma,depth=2)
pred <- function(x) predict(train,x,num.threads=5)$predictions
bounds <- c(-Inf,quantile(predict(train,num.threads=5)$predictions,
                           (1:4)/5,names=FALSE),Inf)
classify <- function(x) cut(pred(x),bounds,labels=FALSE)
print(tree1)
```

    ## policy_tree object
    ## Tree depth:  1
    ## Actions:  1: control 2: treated
    ## Variable splits:
    ## (1) split_variable: X1  split_value: 0.408616
    ##   (2) * action: 1
    ##   (3) * action: 2

``` r
print(tree2)
```

    ## policy_tree object
    ## Tree depth:  2
    ## Actions:  1: control 2: treated
    ## Variable splits:
    ## (1) split_variable: X5  split_value: 0.214746
    ##   (2) split_variable: X1  split_value: 0.392902
    ##     (4) * action: 1
    ##     (5) * action: 2
    ##   (3) split_variable: X1  split_value: 0.625578
    ##     (6) * action: 1
    ##     (7) * action: 2

``` r
print(round(bounds,6))
```

    ## [1]     -Inf 1.430433 1.903557 2.094853 2.472965      Inf

## Evaluate with known propensities

We use the generating propensity on the evaluation rows. We fit a
separate linear regression in each arm on the training rows,
deliberately omitting $X_1$ to test robustness to a misspecified treated
mean. This choice affects the variance. We keep both regressions fixed
in the coverage experiment.

For $j=0,1$ let $f_j$ be the fitted regression, $q_j$ the working
probability and $p_j$ the true probability of arm $j$. The conditional
mean of $f_j+1\{D=j\}(Y-f_j)/q_j$ differs from the true mean $m_j$ by
$(1-p_j/q_j)(f_j-m_j)$. We check this identity at the profile level,
including a deliberately incorrect working propensity of one half.

``` r
arm_fit <- function(a) {
  idx <- learn[D[learn]==a]
  lm.fit(cbind(1,X[idx,2]),Y[idx])$coefficients
}
b0 <- arm_fit(0)
b1 <- arm_fit(1)
prob <- function(x) plogis(-.3+1.5*x[,2])
truth <- function(x) 1+2*x[,1]
control <- function(x) .5*x[,2]
fit0 <- function(x) b0[1]+b0[2]*x[,2]
fit1 <- function(x) b1[1]+b1[2]*x[,2]
score <- function(x,d,y,q=prob(x)) {
  f <- fit0(x)
  g <- fit1(x)
  g-f+d*(y-g)/q-(1-d)*(y-f)/(1-q)
}
x <- X[hold,]
p <- prob(x)
for (q in list(p,rep(.5,N))) {
  true0 <- control(x)
  true1 <- true0+truth(x)
  average <- p*score(x,1,true1,q)+(1-p)*score(x,0,true0,q)
  drift <- (1-p/q)*(fit1(x)-true1)-(1-(1-p)/(1-q))*(fit0(x)-true0)
  stopifnot(max(abs(average-truth(x)-drift))<1e-12)
  print(c(mean_drift=mean(drift),rms_drift=sqrt(mean(drift^2))))
}
```

    ## mean_drift  rms_drift
    ##          0          0
    ##  mean_drift   rms_drift
    ## -0.02027877  0.17220431

``` r
S <- score(x,D[hold],Y[hold])
a1 <- predict(tree1,x)
a2 <- predict(tree2,x)
rows <- gains(a1,a2,S)
stopifnot(all(rows[a1==a2,3]==0),
          abs(var(rows[,3])-var(rows[,1])-var(rows[,2])+2*cov(rows[,1],rows[,2]))<1e-12)
print(c(disagreements=sum(a1!=a2),paired=sd(rows[,3])/sqrt(N),
        ignoring_pairing=sqrt((var(rows[,1])+var(rows[,2]))/N)))
```

    ##    disagreements           paired ignoring_pairing
    ##     419.00000000       0.01567705       0.04267219

## Policy targets and estimates

We evaluate each rule exactly by integrating $1-2X_1$ over its control
leaves. We use the recursion from the book and check the original trees
before applying it to the new ones.

``` r
start <- which(src=="\x60\x60\x60{r exact-policy-values}")
end <- which(startsWith(src,"exact_gain <-"))
stopifnot(length(start)==1,length(end)==1,end>start)
population_gain <- local({
  p <- ncol(X)
  eval(parse(text=src[(start+1):(end-1)]))
  population_gain
})
original <- c(population_gain(old$tree1),population_gain(old$tree))
stopifnot(all(round(original,5)==c(.24979,.23519)))
v <- c(population_gain(tree1),population_gain(tree2))
target <- c(v,v[1]-v[2])
stopifnot(all(v<=.25),target[3]!=0)
print(round(cbind(target,stats(rows)),6))
```

    ##              target      est       se       lo       hi
    ## shallow    0.241649 0.254781 0.028116 0.199674 0.309888
    ## deep       0.235153 0.219352 0.032100 0.156436 0.282268
    ## difference 0.006495 0.035429 0.015677 0.004702 0.066156

## Frozen ranking

Let $B_i$ indicate membership in one of the five bins. We divide by the
observed count in that bin. Its estimated influence row is
$B_i(S_i-\hat\theta)/\bar B$. For two disjoint bins the cross product is
zero for every subject. The single Bessel correction uses the full
evaluation size $N$.

We drew 100,000 more profiles and used the true conditional effects to
estimate the population average in each group for this forest. We give
the Monte Carlo uncertainty for this calculation separately. Since we
got the cutoffs on the training sample we needn’t have a fifth of the
population in each group.

``` r
group_stats <- function(group,y) {
  n <- length(y)
  I <- outer(group,1:5,"==")*1
  count <- colSums(I)
  stopifnot(all(count>1),sum(count)==n)
  est <- colSums(I*y)/count
  row <- sweep(I,2,count/n,"/")*outer(y,est,"-")
  stopifnot(max(abs(colMeans(row)))<1e-12,
            max(abs(crossprod(row)[upper.tri(diag(5))]))<1e-12)
  se <- apply(cbind(row,row[,5]-row[,1]),2,sd)/sqrt(n)
  stopifnot(abs(se[6]^2-se[1]^2-se[5]^2)<1e-12)
  check <- vapply(split(y,group),function(v) sd(v)/sqrt(length(v)),numeric(1))
  stopifnot(max(abs(se[1:5]-check*sqrt(n*(count-1)/((n-1)*count))))<1e-12)
  list(n=count,est=c(est,est[5]-est[1]),se=se)
}
observed <- group_stats(classify(x),S)
set.seed(20261212)
profiles <- function(n) matrix(runif(5*n),n,5,dimnames=list(NULL,colnames(X)))
fresh <- profiles(100000)
blocks <- split(seq_len(nrow(fresh)), (seq_len(nrow(fresh))-1)%/%2500)
fresh_groups <- unlist(lapply(blocks,function(i) classify(fresh[i,])),use.names=FALSE)
benchmark <- group_stats(fresh_groups,truth(fresh))
print(round(data.frame(row.names=c(paste0("B",1:5),"B5-B1"),
             n=c(observed$n,NA),est=observed$est,se=observed$se,
             share=c(benchmark$n/nrow(fresh),NA),
             benchmark=benchmark$est,MCSE=benchmark$se),6))
```

    ##         n      est       se   share benchmark     MCSE
    ## B1    527 1.279830 0.095281 0.19805  1.196879 0.000816
    ## B2    515 1.563720 0.091634 0.21397  1.617927 0.000977
    ## B3    456 2.082473 0.094283 0.19446  2.045337 0.001186
    ## B4    497 2.270962 0.100314 0.20045  2.393768 0.001340
    ## B5    505 2.897284 0.102741 0.19307  2.789723 0.000975
    ## B5-B1  NA 1.617455 0.140122      NA  1.592845 0.001272

## A persistent bias after splitting

We repeat evaluation with a constant working propensity of one half.
With this choice the conditional score bias reduces to
$(1-2p)(f_1+f_0-m_1-m_0)$. The control leaves of both fitted trees
depend only on $X_1$ and $X_5$. We integrate out $X_2$ numerically, then
use the exact control probabilities and gains to integrate over the
other covariates.

For a tree that withholds treatment with probability $h$ and gains $v$
over treating everyone, the integral of $2X_1$ on the control region is
$h-v$. The policy gain has the opposite sign from the treatment score on
this region. We check the resulting bias against an independent
calculation using the 100,000 fresh profiles.

``` r
control_mass <- function(tree) {
  visit <- function(index,lower,upper) {
    node <- tree$nodes[[index]]
    if(node$is_leaf) return((node$action==1)*prod(upper-lower))
    j <- node$split_variable
    stopifnot(j %in% c(1,5))
    left <- upper
    right <- lower
    left[j] <- right[j] <- node$split_value
    visit(node$left_child,lower,left)+visit(node$right_child,right,upper)
  }
  visit(1,rep(0,5),rep(1,5))
}
h <- c(control_mass(tree1),control_mass(tree2))
u <- function(x2) 1-2*plogis(-.3+1.5*x2)
i0 <- integrate(u,0,1,rel.tol=1e-12)$value
i1 <- integrate(function(x2) x2*u(x2),0,1,rel.tol=1e-12)$value
b <- b0+b1
bias <- -i0*((b[1]-1)*h-(h-v))-i1*(b[2]-1)*h
bias <- c(bias,bias[1]-bias[2])
shift <- (1-2*prob(fresh))*(fit1(fresh)+fit0(fresh)-fresh[,2]-truth(fresh))
change <- gains(predict(tree1,fresh),predict(tree2,fresh),shift+cost)
stopifnot(all(abs(colMeans(change)-bias)<5*stats(change)[,2]))
print(round(cbind(target,bias,shifted=target+bias,MC_bias=colMeans(change)),6))
```

    ##              target      bias  shifted   MC_bias
    ## shallow    0.241649  0.058608 0.300257  0.058917
    ## deep       0.235153  0.060257 0.295410  0.060492
    ## difference 0.006495 -0.001649 0.004847 -0.001575

## Conditional coverage

Keeping both policies and both arm regressions as they were, we drew
2,500 new people independently as in the chapter. We did this 5,000
times. We use the generating propensity and the constant working
propensity on the same observations. We compare each 95% interval with
the exact population gain. We also check what happens if we ignore
pairing when comparing policies.

``` r
one <- function() {
  x <- profiles(N)
  d <- rbinom(N,1,prob(x))
  y <- control(x)+d*truth(x)+rnorm(N)
  a1 <- predict(tree1,x)
  a2 <- predict(tree2,x)
  check <- function(S) {
    st <- stats(gains(a1,a2,S))
    cbind(error=st[,1]-target,se=st[,2])
  }
  rbind(check(score(x,d,y)),check(score(x,d,y,.5)))
}
runs <- parallel::mclapply(1:5,function(i) {
  set.seed(20261212+i)
  replicate(1000,one())
},mc.cores=5,mc.set.seed=FALSE)
stopifnot(all(vapply(runs,function(a) identical(dim(a),c(6L,2L,1000L)),logical(1))))
all_runs <- array(unlist(runs),c(6,2,5000))
a <- all_runs[1:3,,]
err <- a[,1,]
se <- a[,2,]
rates <- rowMeans(abs(err)<=1.96*se)
unpaired <- sqrt(se[1,]^2+se[2,]^2)
print(round(data.frame(row.names=colnames(rows),bias=rowMeans(err),
            sd=apply(err,1,sd),mean_se=rowMeans(se),
            coverage=rates,MCSE=sqrt(rates*(1-rates)/ncol(err))),6))
```

    ##                 bias       sd  mean_se coverage     MCSE
    ## shallow    -0.000652 0.028346 0.028690   0.9554 0.002919
    ## deep       -0.000282 0.032989 0.033489   0.9548 0.002938
    ## difference -0.000370 0.017166 0.017559   0.9524 0.003011

``` r
print(c(mean_unpaired=mean(unpaired),coverage=mean(abs(err[3,])<=1.96*unpaired)))
```

    ## mean_unpaired      coverage
    ##    0.04409932    1.00000000

``` r
stopifnot(all(abs(rowMeans(err))<5*apply(err,1,sd)/sqrt(ncol(err))),
          max(abs(apply(err,1,sd)/rowMeans(se)-1))<.06)
```

Why did we get 100.00% coverage ignoring the covariance and 95.24% using
the paired difference? Often we recommend the same treatment either way
and then we get exactly zero for the difference in scores. Here we knew
the propensity and kept both policies fixed. We haven’t checked the
original scores from fitting the forest to the whole sample.

With the wrong propensity, we compare coverage of the intended and
shifted targets. The last column uses the fixed score mean. A nonzero
integrated bias persists when we add evaluation subjects.

``` r
wrong <- all_runs[4:6,,]
w <- 1.96*wrong[,2,]
center <- wrong[,1,]-bias
print(round(data.frame(row.names=colnames(rows),bias,empirical=rowMeans(wrong[,1,]),
                 intended=rowMeans(abs(wrong[,1,])<=w),
                 shifted=rowMeans(abs(center)<=w)),6))
```

    ##                 bias empirical intended shifted
    ## shallow     0.058608  0.058052   0.4524  0.9542
    ## deep        0.060257  0.060123   0.5496  0.9512
    ## difference -0.001649 -0.002071   0.9528  0.9528

``` r
stopifnot(all(abs(rowMeans(center))<5*apply(center,1,sd)/sqrt(ncol(center))))
```

With the wrong propensity we get a bias of about 0.06 in the same
direction for both gains. For the tree of depth one alone we went from
95.54% coverage to 45.24%. Yet when we subtract we get a bias of only
-0.001649. With 2,500 people this is small compared with the sampling
error. Keep the very same fits and use more people for evaluation and it
will matter more for coverage.