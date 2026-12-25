We check the Gaussian leaf updates, changes in tree structure and
treatment contrasts in the saved BART fit. The chapter draws five
independent uniform covariates per subject. The treatment probability is
$\operatorname{logit}^{-1}(-0.3+1.5X_2)$. With independent standard
normal error the observed outcome is

$$
Y=0.5X_2+D(1+2X_1)+\varepsilon.
$$

The target is the average of $1+2X_1$ over the 2,000 observed profiles.
We replay the generator and read the 1,000 retained draws after 200
burn-in iterations. The treatment column comes first. Each tree uses the
strict less-than branch at a split.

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
m <- 200L
v <- (diff(range(Y))/(2*2*sqrt(m)))^2
stopifnot(S==1000,burn==200,abs(model$mu-mean(Y))<1e-12,
          all(model$sigma>0),all(is.finite(fit$mu1_post)),
          all(is.finite(fit$mu0_post)),all(is.finite(model$yhat.train)))
cat("BART",as.character(packageVersion("BART")),"prior variance",v,"\n")
```

    ## BART 2.9.10 prior variance 0.03054689

## Reconstruct the sweeps

Say I have the trees and the noise scale for iteration 201. Which scale
do I use to check the trees? The one for 200, since we update the trees
first. I also need the previous forest to start each sweep. I don’t have
it for the first saved sweep so I only check predictions there. We parse
the trees to check node labels, possible cuts, splittable leaves and
changes in structure. Different workers take different sweeps.

``` r
Rcpp::sourceCpp("../code/bart_replay.cpp",
                cacheDir=Sys.getenv("BART_BUILD",tempdir()))
stopifnot(identical(as.character(packageVersion("BART")),"2.9.10"))
stopifnot(identical(dim(fit$mu1_post),dim(fit$mu0_post)))
replay <- replayBART(model$treedraws$trees,model$treedraws$cutpoints,
  fit$X_train,Y,model$mu,model$sigma[burn+seq_len(S)-1L],v,
  model$yhat.train,fit$mu1_post,fit$mu0_post,6L)
tab <- replay$summary
colnames(tab) <- c("leaves","smallest","uses_D","grow","prune",
                   "training","treated","control","ate","log_accept")
err <- c(apply(tab[,6:8],2,max),ATE=max(abs(tab[,"ate"]-fit$tau_mean)))
print(signif(err,4))
```

    ##  training   treated   control       ATE
    ## 1.410e-09 1.066e-14 6.883e-15 2.665e-15

``` r
print(c(min_leaf=min(tab[,"smallest"]),mean_trees_using_D=mean(tab[,"uses_D"]),
        grow=sum(tab[,"grow"]),prune=sum(tab[,"prune"]),
        unchanged=(S-1)*m-sum(tab[,4:5]),min_log_accept=min(tab[,"log_accept"])))
```

    ##           min_leaf mean_trees_using_D               grow              prune
    ##             5.0000            48.5340         28457.0000         28464.0000
    ##          unchanged     min_log_accept
    ##        142879.0000            -8.6697

``` r
stopifnot(all(is.finite(tab)),all(err<1e-7),min(tab[,"smallest"])>=5,
          length(replay$leaf)==sum(tab[-1,"leaves"]))
```

Every observed outcome prediction agreed within $2\times10^{-9}$. The
saved leaf parameters have ten significant digits. Both counterfactual
predictions use those same serialized parameters, so the agreement there
is closer. Of 199,800 changes between adjacent states of individual
trees, 28,457 were grows, 28,464 were prunes and 142,879 kept the
partition. The accepted moves reveal neither the proposed splits that
were rejected nor their uniform random draws.

## Check the integrated leaf likelihood

For residuals $r_i$ in a leaf of size $n_j$, write $b=n_j/\sigma^2$ and
$M=\sum_i r_i/\sigma^2$. With prior variance $v$, the integrated log
likelihood relative to a zero leaf is

$$
\ell(b,M)=-\tfrac12\log(1+bv)+\frac{M^2v}{2(1+bv)}.
$$

Take the first change in structure we accepted in a sweep. For the
parent and each of its two children we multiply the Gaussian prior
density by the likelihood relative to setting the leaf value to zero and
integrate. We only need the sample mean in the leaf. With a very
concentrated posterior we can get underflow so we center and scale the
variable of integration. We do this for each sweep we replay. How close
is the difference in log integrals to the closed form? We also cancel
the factors common to the two directions along this edge and compare the
accepted flows.

``` r
edges <- na.omit(replay$examples)
colnames(edges) <- c("sign","nl","sl","nr","sr","s2","v","prior_prop","log_bf")
stopifnot(nrow(edges)==S-1,all(edges[,c("nl","nr")]>=5))
logIntegral <- function(n,sumr,s2,v) {
  avg <- sumr/n
  post <- sumr/(s2/v+n)
  scale <- sqrt(1/(1/v+n/s2))
  logDensity <- function(x)
    dnorm(x,sd=sqrt(v),log=TRUE)+dnorm(avg,x,sqrt(s2/n),log=TRUE)-
      dnorm(avg,0,sqrt(s2/n),log=TRUE)
  mode <- logDensity(post)
  area <- integrate(function(z) exp(logDensity(post+scale*z)-mode),
                    -Inf,Inf,rel.tol=1e-11,abs.tol=1e-12)
  mode+log(area$value*scale)
}
edgeCheck <- function(i) {
  e <- unname(edges[i,])
  child <- logIntegral(e[2],e[3],e[6],e[7])+logIntegral(e[4],e[5],e[6],e[7])
  parent <- logIntegral(e[2]+e[4],e[3]+e[5],e[6],e[7])
  forward <- log(e[8])+e[9]
  reverse <- log(1/e[8])+parent-child
  c(error=child-parent-e[9],flow=min(0,forward)-forward-min(0,reverse))
}
checks <- do.call(rbind,parallel::mclapply(seq_len(nrow(edges)),edgeCheck,mc.cores=6))
stopifnot(nrow(checks)==999,max(abs(checks))<1e-9)
print(table(direction=edges[,1]))
```

    ## direction
    ##  -1   1
    ## 500 499

``` r
print(apply(abs(checks),2,max))
```

    ##        error         flow
    ## 1.705303e-13 1.918465e-13

## Check the conditional draws

Given the partition, the partial residuals and the previous noise scale,
the conditional mean of a leaf is $M/(v^{-1}+b)$ and its variance is
$1/(v^{-1}+b)$. We subtract that mean and divide by the conditional
standard deviation. For a tree's contribution to the average treatment
effect, each leaf gets weight equal to the fraction of treated
counterfactual routes minus the fraction of control routes that reach
it. A tree with no treatment split has zero weight at every leaf.

Why might the average stay the same even if we split on treatment? The
net shares we send down the branches can cancel. We use the conditional
mean and variance to standardize the contribution of a tree only if the
variance is positive. We are checking the innovations we backed out. We
can’t tell from this whether the chain has converged.

``` r
summaryZ <- function(z) c(n=length(z),mean=mean(z),sd=sd(z),
  below=mean(z<qnorm(.025)),above=mean(z>qnorm(.975)),
  lag1=cor(z[-1],z[-length(z)]))
stopifnot(all(is.finite(replay$leaf)),all(is.finite(replay$ate)),
          length(replay$ate)<=sum(tab[-1,"uses_D"]))
print(round(rbind(leaf=summaryZ(replay$leaf),contrast=summaryZ(replay$ate)),6))
```

    ##               n      mean       sd    below    above      lag1
    ## leaf     445228  0.000938 0.999472 0.025016 0.025189 -0.000084
    ## contrast  48482 -0.005199 1.002609 0.025329 0.024834  0.001246

``` r
print(round(c(truth=mean(tau),posterior=mean(tab[,"ate"]),sd=sd(tab[,"ate"]),
              quantile(tab[,"ate"],c(.025,.975))),6))
```

    ##     truth posterior        sd      2.5%     97.5%
    ##  1.985271  1.976876  0.048076  1.879961  2.070729

The numerical log likelihood differences agreed with the formula to
within $1.8\times 10^{-13}$ for the 999 selected moves. The 445,228
standardized leaf draws had mean 0.00094 and standard deviation 0.99947.
The 48,482 standardized tree contributions with positive conditional
variance had mean −0.00520 and standard deviation 1.00261.

The reconstructed posterior mean for the observed profiles was 1.97688.
The central 95% interval was $[1.87996,2.07073]$. It includes the
realized mean of 1.98527. The calibration of this interval over new
datasets remains a separate question.

## Implementation checked

I used BART 2.9.10. The [R
wrapper](https://raw.githubusercontent.com/cran/BART/2.9.10/R/wbart.R)
centers the outcome and sets the prior scale for a leaf. The
[sampler](https://raw.githubusercontent.com/cran/BART/2.9.10/src/cwbart.cpp)
saves the forest and updates the noise scale after the [tree
loop](https://raw.githubusercontent.com/cran/BART/2.9.10/src/heterbart.cpp).
I checked the [routing
rule](https://raw.githubusercontent.com/cran/BART/2.9.10/src/tree.cpp),
[leaf
computations](https://raw.githubusercontent.com/cran/BART/2.9.10/src/heterbartfuns.cpp),
[proposal
probabilities](https://raw.githubusercontent.com/cran/BART/2.9.10/src/bartfuns.cpp)
and [acceptance
test](https://raw.githubusercontent.com/cran/BART/2.9.10/src/heterbd.cpp).

The independent replay uses [this Rcpp source](../code/bart_replay.cpp).
For the observed structures every leaf had an available cut. The grow
proposal selects a leaf uniformly and the prune proposal selects an
internal node with two terminal children uniformly. A stump proposes
growth with probability one. Other observed structures choose the move
type with equal probability. The split prior at depth $d$ uses
$0.95/(1+d)^2$. Predictors and split points have the same conditional
probabilities in the prior and the growth proposal. The replay checks
the local ratio using that cancellation. We did not observe the
proposals that were rejected.
