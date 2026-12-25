We recover the observation weights of Equation 11 and both linear
examples. The first panel follows 500 counties from 2003 to 2007. The
outcome is log teen employment. We use the recorded first minimum-wage
increase and log population. The second panel follows 500 simulated
units from 2001 to 2006. We use the recorded outcome, the covariate $x$
and the adoption indicators. We compute the realized target from the
supplied effects before fitting any model. The chapter supplies the
simulated panel, so we condition on that file.

``` r
library(etwfe)
library(fixest)
library(did)
library(haven)
setFixest_nthreads(1)
data.table::setDTthreads(1)
source("../code/did_linear.R")
book <- file.path(path.expand("~"),"projects/books/causal_econometrics_guide")
data("mpdta",package="did")
s <- read_dta(file.path(book,"data/did_staggered_6.dta"))
county <- makePanel(with(mpdta,data.frame(id=countyreal,t=year,
  g=first.treat,x=lpop,y=lemp)))
sim <- makePanel(with(s,data.frame(id=id,t=year,g=2004*d4+2005*d5+2006*d6,
  x=x,y=y,tau=ifelse(d4==1,te4,ifelse(d5==1,te5,te6)))))
treated <- with(sim$d,g>0 & t>=g)
stopifnot(sum(treated)==559,nrow(county$d)==2500,nrow(sim$d)==3000)
truth <- mean(sim$d$tau[treated])
print(c(counties=county$n,simulated=sim$n,treated_rows=sum(treated),truth=truth))
```

    ##     counties    simulated treated_rows        truth
    ##   500.000000   500.000000   559.000000     3.677438

``` r
print(vapply(c("etwfe","fixest","marginaleffects","did","DRDID"),
             function(z) as.character(packageVersion(z)),character(1)))
```

    ##           etwfe          fixest marginaleffects             did           DRDID
    ##         "0.6.2"        "0.14.2"        "0.32.0"         "2.5.1"         "1.3.0"

## Direct comparisons and the full regression

Say we have a county where the minimum wage first went up in 2005.
Should I use 2004 as the baseline? Yes, if I use the never treated. With
the default reference cells I use the average for 2003 and 2004. In the
[independent weight calculation](../code/did_linear.R) I do this for
each cohort. To get the common change at a date I take out the average
outcome over the earlier dates and regress the difference on a constant
and the covariate using the still untreated. I predict at the mean
covariate for the cohort I am interested in. How much of this change do
I use? All of it at the current date. For each intervening date starting
with adoption I divide its change by the number of dates up to and
including that date.

To check these weights I also ran the full regression with cohort and
date dummies and free cohort-date cells. When we adjust for the
time-invariant covariate we interact it with all three sets of columns.
We cluster by unit so we need every cross product within a unit. I used
the same degrees of freedom corrections as the package. I put one
regression on each row below.

``` r
models <- list(County=county,Simulation=sim)
grid <- expand.grid(sample=names(models),controls=c("notyet","never"),
                    adjusted=c(TRUE,FALSE),stringsAsFactors=FALSE)
run <- function(i) with(grid[i,],linearFit(models[[sample]],controls,adjusted))
fits <- parallel::mclapply(seq_len(nrow(grid)),run,mc.cores=4,mc.set.seed=FALSE)
stopifnot(all(vapply(fits,is.list,logical(1))))
print(cbind(grid,do.call(rbind,lapply(fits,function(z)
  c(rank=z$rank,ATT=z$agg[1,1],SE=z$agg[1,2],max_error=max(z$err))))),digits=7)
```

    ##       sample controls adjusted rank         ATT         SE    max_error
    ## 1     County   notyet     TRUE   30 -0.05062703 0.01249726 2.695066e-14
    ## 2 Simulation   notyet     TRUE   30  3.67208406 0.17208129 3.774758e-14
    ## 3     County    never     TRUE   40 -0.04196861 0.01092508 2.115148e-14
    ## 4 Simulation    never     TRUE   48  3.68327221 0.20484221 1.049646e-13
    ## 5     County   notyet    FALSE   15 -0.04770992 0.01327296 3.159972e-14
    ## 6 Simulation   notyet    FALSE   15  3.67578517 0.17241525 4.263256e-14
    ## 7     County    never    FALSE   20 -0.03995128 0.01180341 3.292765e-14
    ## 8 Simulation    never    FALSE   24  3.67830473 0.20315428 4.557466e-14

## Package checks

We should be able to get every free cell estimate back and also the
whole covariance matrix after each aggregation. We centered the
covariate in the cohort. Since nobody comes in or drops out of either
panel the mean interaction in a cohort-year is zero. I ran the package
calls for the margins separately with one thread on each worker to check
my answers.

``` r
compare <- function(i) with(grid[i,],
    packageFit(models[[sample]],controls,adjusted,fits[[i]]))
audit <- parallel::mclapply(seq_len(nrow(grid)),compare,mc.cores=4,mc.set.seed=FALSE)
if (!all(vapply(audit,is.numeric,logical(1)))) stop(paste(unlist(audit),collapse="\n"))
audit <- do.call(rbind,audit)
print(signif(audit,4))
```

    ##           cell       cov  estimate        se
    ## [1,] 7.466e-15 9.476e-17 7.577e-15 1.908e-08
    ## [2,] 2.252e-13 9.104e-15 2.252e-13 6.266e-09
    ## [3,] 1.278e-14 1.520e-16 7.827e-15 3.241e-08
    ## [4,] 3.294e-13 4.979e-14 3.162e-13 6.019e-09
    ## [5,] 5.725e-15 3.151e-16 5.607e-15 2.273e-08
    ## [6,] 2.234e-13 9.423e-15 2.225e-13 1.411e-08
    ## [7,] 6.654e-15 3.682e-16 4.108e-15 3.057e-08
    ## [8,] 3.313e-13 5.065e-14 3.175e-13 1.812e-08

``` r
stopifnot(max(audit)<1e-6)
```

## Where the estimates diverge

I’d like to know how much of the change we get just by going from 2004
to the average of 2003 and 2004 in the example above. So I keep the
trend for the never treated and change the baseline first. Then I change
the controls to those eligible at each date. We do both calculations for
every treated cell before taking averages.

``` r
countyGap <- comparisonGap(county,fits[[1]],fits[[3]])
simGap <- comparisonGap(sim,fits[[2]],fits[[4]])
print(round(cbind(fits[[1]]$cells[c("c","t","n")],countyGap),7),row.names=FALSE)
```

    ##     c    t   n      never   baseline       pool     notyet
    ##  2004 2004  20 -0.0149112  0.0000000 -0.0063368 -0.0212480
    ##  2004 2005  20 -0.0769963  0.0000000 -0.0048537 -0.0818500
    ##  2004 2006  20 -0.1410801  0.0000000  0.0032097 -0.1378704
    ##  2006 2006  40  0.0007655 -0.0053342  0.0071055  0.0025368
    ##  2004 2007  20 -0.1075443  0.0000000 -0.0019952 -0.1095395
    ##  2006 2007  40 -0.0415356 -0.0053342  0.0017764 -0.0450935
    ##  2007 2007 131 -0.0287895 -0.0171650  0.0000000 -0.0459545

``` r
summaryGap <- function(f,gap) drop(crossprod(f$M[,1],gap))
print(round(rbind(county=summaryGap(fits[[1]],countyGap),
                  simulation=summaryGap(fits[[2]],simGap)),8))
```

    ##                  never    baseline       pool      notyet
    ## county     -0.04196861 -0.00919367 0.00053525 -0.05062703
    ## simulation  3.68327221 -0.04868884 0.03750069  3.67208406

Here is how I got the seven adjusted Callaway–Sant’Anna comparisons for
the counties. For each cohort I ran a logit against the counties that
never adopted. I regressed the long difference on log population for the
never treated and calculated the residuals for everybody in the
comparison. Averaging these for the treated gives me the regression
adjusted estimate. To get the doubly robust estimate I also have to
subtract the mean residual for the controls weighted by the odds,
normalizing the weights to sum to one. I used the 0.995 trimming
threshold in the implementation. Then I checked against DRDID and the
answers saved in the book.

``` r
cache <- function(label) {
  file <- Sys.glob(file.path(book,"did_cache/html",paste0(label,"_*.rdx")))
  stopifnot(length(file)==1L)
  e <- new.env()
  invisible(lazyLoad(sub("[.]rdx$","",file),e))
  e
}
stored <- cache("did7b")
a <- drCells(county,fits[[3]])
key <- function(g,t) paste(g,t)
at <- match(key(a$c,a$t),key(stored$cs$group,stored$cs$t))
a$cached <- stored$cs$att[at]
print(round(a[c("c","t","raw","correction","dr","cached")],8),row.names=FALSE)
```

    ##     c    t         raw  correction          dr      cached
    ##  2004 2004 -0.01491124 -0.00038157 -0.01452967 -0.01452967
    ##  2004 2005 -0.07699632 -0.00057444 -0.07642188 -0.07642188
    ##  2004 2006 -0.14108010 -0.00063177 -0.14044834 -0.14044834
    ##  2006 2006  0.00076553 -0.00019505  0.00096057  0.00096057
    ##  2004 2007 -0.10754427 -0.00064038 -0.10690390 -0.10690390
    ##  2006 2007 -0.04153564 -0.00024177 -0.04129387 -0.04129387
    ##  2007 2007 -0.02878949 -0.00000813 -0.02878136 -0.02878136

``` r
overall <- colSums(a[c("raw","correction","dr","cached")]*a$n)/sum(a$n)
print(round(overall,9))
```

    ##         raw  correction          dr      cached
    ## -0.04196861 -0.00021684 -0.04175177 -0.04175177

``` r
stopifnot(max(abs(a$dr-a$package))<1e-7,max(abs(a$dr-a$cached))<1e-7,
          abs(overall["cached"]-stored$cs_simple$overall.att)<1e-10)
sa <- feols(lemp ~ sunab(first.treat,year) | countyreal+year,
            data=mpdta,cluster=~countyreal)
saATT <- coeftable(summary(sa,agg="ATT"))["ATT",1:2]
print(rbind(sunab=unname(saATT),
            never_no_x=unlist(fits[[7]]$agg[1,])),digits=9)
```

    ##                 estimate           se
    ## sunab      -0.0399512752 0.0117962774
    ## never_no_x -0.0399512752 0.0118034101

``` r
stopifnot(abs(saATT[1]-fits[[7]]$agg[1,1])<1e-9,
          max(abs(saATT-stored$sa_att["ATT",1:2]))<1e-8)
```

## Estimates and target in the simulated panel

I give each of the 559 treated unit-years the same weight. If I want
just one horizon or one calendar year I rescale the weights for that
horizon or year to add up to one.

``` r
z <- fits[[2]]
cellTruth <- vapply(seq_len(nrow(z$cells)),function(i) {
  keep <- sim$d$g==z$cells$c[i] & sim$d$t==z$cells$t[i]
  stopifnot(sum(keep)==z$cells$n[i])
  mean(sim$d$tau[keep])
},numeric(1))
out <- transform(z$agg,truth=drop(crossprod(z$M,cellTruth)))
out$gap <- out$estimate-out$truth
print(round(out,6))
```

    ##       estimate       se    truth       gap
    ## ATT   3.672084 0.172081 3.677438 -0.005354
    ## e0    3.109089 0.212614 3.112896 -0.003808
    ## e1    4.018795 0.248267 3.811500  0.207294
    ## e2    4.209541 0.330621 4.578953 -0.369412
    ## t2004 3.509903 0.303131 3.757094 -0.247191
    ## t2005 3.733877 0.253321 3.491616  0.242260
    ## t2006 3.700729 0.249441 3.795324 -0.094595

``` r
stopifnot(abs(out$truth[1]-truth)<1e-12,all(abs(out$gap)<qnorm(.975)*out$se))
```

How close did we get? I got 3.672084 for the ATT and 3.677438 for the
actual average effect in this panel. So the statement in the chapter
about getting the answer right to three decimal places is incorrect. We
covered all seven targets with the corresponding nominal 95% intervals.
This tells us little about coverage since we only have one panel.

## Unit effects and the cluster correction

What if I just put in a dummy for each unit? I did this in place of the
cohort intercepts and slopes. I took the unit means out of the outcome
and the other regressors and worked out the weights on each observation
and how much each unit contributed to each estimated contrast. I give
the largest absolute differences from the pooled calculations below. For
the covariances I first took out the small sample correction.

``` r
unitRun <- function(i) with(grid[i,],unitCheck(models[[sample]],fits[[i]],adjusted))
checks <- parallel::mclapply(seq_len(nrow(grid)),unitRun,mc.cores=4,mc.set.seed=FALSE)
checks <- do.call(rbind,checks)
print(signif(checks,4))
```

    ##         weight      cell     score       cov
    ## [1,] 3.400e-16 1.323e-14 9.834e-15 3.578e-18
    ## [2,] 2.241e-15 1.243e-14 6.720e-15 2.318e-15
    ## [3,] 9.064e-16 6.318e-15 1.051e-14 4.147e-18
    ## [4,] 1.016e-14 9.104e-14 3.743e-14 3.941e-15
    ## [5,] 6.245e-17 8.799e-15 1.745e-15 4.228e-18
    ## [6,] 2.153e-16 2.842e-14 3.608e-15 1.138e-15
    ## [7,] 1.206e-16 6.189e-15 5.036e-15 6.505e-18
    ## [8,] 8.652e-16 2.753e-14 1.157e-14 5.246e-15

``` r
stopifnot(max(checks)<1e-8)
z <- fits[[7]]
K <- attr(vcov(sa,attr=TRUE),"df.K")
raw <- coeftable(summary(sa,agg="ATT",ssc=ssc(K.adj=FALSE,G.adj=FALSE)))["ATT",2]
rawET <- z$agg[1,2]/sqrt(z$ssc)
N <- nrow(county$d)
G <- county$n
print(rbind(SunAbraham=c(K=K,uncorrected=raw,reported=unname(saATT[2])),
            ETWFE=c(K=z$rank,uncorrected=rawET,reported=z$agg[1,2])),digits=9)
```

    ##             K  uncorrected     reported
    ## SunAbraham 17 0.0117466893 0.0117962774
    ## ETWFE      20 0.0117466893 0.0118034101

``` r
stopifnot(abs(raw-rawET)<1e-10,
          abs(saATT[2]-raw*sqrt(G/(G-1)*(N-1)/(N-K)))<1e-10)
```

The unadjusted Sun--Abraham and never-treated ETWFE estimates agree at
−0.03995128. Both give an uncorrected standard error of 0.01174669. The
variance multiplier is $G/(G-1)$ times $(N-1)/(N-K)$ with 500 clusters
and 2,500 observations. The implementations use 17 and 20 for $K$,
respectively. That accounts for the reported difference.

To get from −0.04196861 to −0.05062703 for the adjusted county ATT I
added −0.00919367 for the change in baseline and +0.00053525 for
changing controls. How much I assign to each depends on which I change
first. Now go back to using the never treated and make the extra
adjustment for double robustness. I get an increase of 0.00021684 to
−0.04175177. To three decimal places I would have reported the same
number either way.