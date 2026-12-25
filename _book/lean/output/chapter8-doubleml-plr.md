We check the slope and standard error in `doubleml2` and separate the
contributions of fitting the two regressions. We reproduce the chapter's
1,000 subjects. Two binary covariates have probability one half. The
other two covariates are uniform on \[0,4\] and \[0,5\], rounded to
three decimals. Given these independent covariates, treatment and the
two potential outcomes are independent binary draws. Treatment and the
control outcome follow the logistic models below. Treatment raises the
log odds of the outcome by one. We observe the potential outcome for the
assigned arm.

``` r
root <- path.expand("~/projects/books/causal_econometrics_guide")
src <- readLines(file.path(root, "nonparametric.qmd"))
chunk <- function(label) {
  begin <- grep(paste0("^```[{]r ",label,"[,}]"),src)
  stopifnot(length(begin)==1L)
  end <- min(which(seq_along(src)>begin & src=="```"))
  parse(text=src[(begin+1):(end-1)])
}
invisible(capture.output(eval(chunk("npcausal2"))))
truth <- function(w1,w2,w3,w4) {
  p <- plogis(-.4+.2*w2+.15*w3+(.2+.15*w2)*w4)
  b <- -1-.1*w1+.3*w2+.25*w3+(.2+.15*w2)*w4
  list(p=p,m=plogis(b),g=plogis(b+1))
}
stopifnot(n==1000,mean(A)==.639)
```

## Replaying the fitted score

We changed just one thing in the call in the book. We asked to save both
sets of predictions too since we only have the score components in the
cache. We used the same seed and five folds and the same random forest
for both regressions with 500 trees going at most five levels deep.

``` r
Sys.setenv(R_RANGER_NUM_THREADS=1, OMP_NUM_THREADS=1, OPENBLAS_NUM_THREADS=1)
invisible(capture.output(eval(chunk("doubleml1"))))
code <- chunk("doubleml2")
where <- which(vapply(code,identical,logical(1),quote(obj_dml_plr$fit())))
stopifnot(length(where)==1)
code[[where]] <- quote(obj_dml_plr$fit(store_predictions=TRUE))
invisible(capture.output(eval(code)))
cache <- Sys.glob(file.path(root,"nonparametric_cache/html/doubleml2_*.rdx"))
stopifnot(length(cache)==1)
old <- new.env()
invisible(lazyLoad(sub("[.]rdx$","",cache),old))
fit <- obj_dml_plr
saved <- old$obj_dml_plr
stopifnot(fit$dml_procedure=="dml2",fit$n_folds==5,fit$n_rep==1,
          fit$score=="partialling out",identical(fit$smpls,saved$smpls))
q <- as.numeric(fit$predictions$ml_m)
f <- as.numeric(fit$predictions$ml_l)
stopifnot(length(q)==n,length(f)==n,all(q>=0 & q<=1),all(f>=0 & f<=1))
den <- (A-q)^2
num <- (A-q)*(Y-f)
slope <- mean(num)/mean(den)
psi <- num-slope*den
se <- sqrt(mean(psi^2)/(n*mean(den)^2))
errors <- c(psi_a=max(abs(den+saved$psi_a)),psi_b=max(abs(num-saved$psi_b)),
            score=max(abs(psi-saved$psi)),
            slope=abs(slope-unname(saved$coef)),se=abs(se-unname(saved$se)))
print(errors)
```

    ## psi_a psi_b score slope    se
    ##     0     0     0     0     0

``` r
stopifnot(max(errors)<1e-11,abs(mean(psi))<1e-12)
print(c(version=as.character(packageVersion("DoubleML"))))
```

    ## version
    ## "1.0.2"

``` r
print(c(slope=slope,SE=se,J=-mean(den),score_mean=mean(psi),
        lower=slope-qnorm(.975)*se,upper=slope+qnorm(.975)*se))
```

    ##         slope            SE             J    score_mean         lower
    ##  1.925667e-01  3.136184e-02 -2.244291e-01 -3.735781e-18  1.310986e-01
    ##         upper
    ##  2.540347e-01

## Population slope and variance

We integrate over all 80,036,004 rounded covariate profiles, giving
boundary points half the mass of an interior point. At a profile with
propensity $p$, the treatment variance is $v=p(1-p)$. Let $m$ and $g$ be
the control and treated outcome means and $t=g-m$. The slope is the
average of $t$ weighted by $v$. The true score at slope $b$ has
conditional second moment

$$
p(1-p)^2g(1-g)+(1-p)p^2m(1-m)+
\{p(1-p)^4+(1-p)p^4\}(t-b)^2.
$$

The first two terms average outcome noise. The third term accounts for
effect heterogeneity. We accumulate the coefficients of this quadratic
in $b$ before evaluating it at the population slope.

``` r
grid <- function(j) {
  mass <- function(k) c(.5,rep(1,k-1),.5)/k
  w4 <- (0:5000)/1000
  wt <- mass(5000)
  rows <- vapply(0:4000,function(i) {
    with(truth(j%%2,j%/%2,i/1000,w4),{
      t <- g-m
      v <- p*(1-p)
      u <- v*((1-p)*g*(1-g)+p*m*(1-m))
      fourth <- v*((1-p)^3+p^3)
      c(ate=sum(wt*t),den=sum(wt*v),num=sum(wt*v*t),
        noise=sum(wt*u),c0=sum(wt*fourth*t^2),
        c1=sum(wt*fourth*t),c2=sum(wt*fourth))
    })
  },numeric(7))
  drop(rows %*% mass(4000))
}
mom <- Reduce("+",parallel::mclapply(0:3,grid,mc.cores=4))/4
d <- mom[["den"]]
theta <- mom[["num"]]/d
heterogeneity <- mom[["c0"]]-2*theta*mom[["c1"]]+theta^2*mom[["c2"]]
meat <- mom[["noise"]]+heterogeneity
variance <- meat/d^2
stopifnot(abs(theta-.21019094)<1e-7,abs(mom[["ate"]]-.20278533)<1e-7,
          d>0,heterogeneity>0,variance>0)
print(c(ATE=mom[["ate"]],slope=theta,denominator=d,noise=mom[["noise"]],
        heterogeneity=heterogeneity,variance=variance,
        reference_se=sqrt(variance/n),fitted_variance=n*se^2),digits=8)
```

    ##             ATE           slope     denominator           noise   heterogeneity
    ##   0.20278532585   0.21019093635   0.21381229911   0.04601317900   0.00013978711
    ##        variance    reference_se fitted_variance
    ##   1.00956491686   0.03177365130   0.98356510191

## Error on the chapter's draw

Here we know the propensity so we can weight the two arm means to get
the true conditional mean. At the population slope we compared the
residual products using the truth and the fits. How would we get the
bias given a profile we left out? We only have four possible pairs of
treatment and outcome to sum over. We also checked the conditional
second moment bounds on both parts of the ratio.

``` r
law <- truth(w1,w2,w3,w4)
p <- law$p
l <- p*law$g+(1-p)*law$m
de <- q-p
dl <- f-l
drift <- de*(dl-theta*de)
cell <- function(a,y,prob) {
  change_num <- (a-q)*(y-f)-(a-p)*(y-l)
  change_den <- (a-q)^2-(a-p)^2
  prob*cbind(num=change_num,den=change_den,
             num2=change_num^2,den2=change_den^2)
}
conditional <- cell(1,1,p*law$g)+cell(1,0,p*(1-law$g))+
               cell(0,1,(1-p)*law$m)+cell(0,0,(1-p)*(1-law$m))
stopifnot(max(abs(conditional[,"num"]-de*dl),
              abs(conditional[,"den"]-de^2),
              abs(conditional[,"num"]-theta*conditional[,"den"]-drift))<1e-12,
          all(conditional[,"num2"]<=2*(de^2+dl^2)+1e-12),
          all(conditional[,"den2"]<=4*de^2+1e-12))
oracle <- (A-p)*(Y-l-theta*(A-p))
change <- num-theta*den-oracle
terms <- c(oracle=mean(oracle)/d,product=mean(de*dl)/d,
           squared_propensity=-theta*mean(de^2)/d,
           centered_change=mean(change-drift)/d,
           denominator=(d-mean(den))*(slope-theta)/d)
stopifnot(abs(sum(terms)-(slope-theta))<1e-12)
print(c(terms,total=sum(terms)),digits=8)
```

    ##             oracle            product squared_propensity    centered_change
    ##     -0.01981811401      0.00313739566     -0.00512359467      0.00330490159
    ##        denominator              total
    ##      0.00087513175     -0.01762427967

``` r
ids <- fit$smpls[[1]]
stopifnot(identical(sort(as.integer(unlist(ids$test_ids))),seq_len(n)))
by_fold <- t(vapply(seq_len(5),function(k) {
  j <- ids$test_ids[[k]]
  stopifnot(setequal(ids$train_ids[[k]],setdiff(seq_len(n),j)))
  c(rows=length(j),prop_rmse=sqrt(mean(de[j]^2)),outcome_rmse=sqrt(mean(dl[j]^2)),
    product=mean(de[j]*dl[j]),square=mean(de[j]^2),drift=mean(drift[j]))
},numeric(6)))
print(round(by_fold,6))
```

    ##      rows prop_rmse outcome_rmse   product   square     drift
    ## [1,]  200  0.071476     0.079652  0.001101 0.005109  0.000027
    ## [2,]  200  0.076380     0.078942  0.001638 0.005834  0.000412
    ## [3,]  200  0.076138     0.072203  0.000338 0.005797 -0.000881
    ## [4,]  200  0.069186     0.065643 -0.000086 0.004787 -0.001092
    ## [5,]  200  0.067327     0.072597  0.000364 0.004533 -0.000589

Pooling we got 0.192567 with a standard error of 0.031362. With 1,000
observations we would expect about 0.031774 from the population
calculation. We got -0.000425 for the mean conditional drift of the
fitted score on the validation profiles. We only fitted these forests
once. In the proof we need the population prediction errors to converge
when we vary the training sample.