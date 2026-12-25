We check the effect scales, comparison dates and uncertainty in the
nonlinear example in `did.qmd`. We regenerate the count panel with seed
42. Each of four cohorts has 100 units observed over six dates. The
first three cohorts adopt at dates 3, 4 and 5. The last remains
untreated. We draw independent unit intercepts from $N(0,0.3^2)$ and
conditionally independent Poisson counts with log mean
$1+0.2t+\alpha_i+0.4D_{it}$. Treatment switches on at adoption. The
[calculation code](../code/did_count.R) uses the chapter's ordering of
the draws. We check each column against the saved panel.

``` r
library(etwfe)
library(fixest)
setFixest_nthreads(1)
data.table::setDTthreads(1)
source("../code/did_linear.R")
source("../code/did_count.R")
book <- file.path(path.expand("~"),"projects/books/causal_econometrics_guide")
cache <- function(k) {
  e <- new.env()
  f <- Sys.glob(file.path(book,"did_cache/html",paste0("did_pois",k,"_*.rdx")))
  stopifnot(length(f)==1L)
  invisible(lazyLoad(sub("[.]rdx$","",f),e))
  e
}
d <- countPanel()
old <- cache(0)$df_count
stopifnot(identical(names(old),names(d)),
          all(vapply(names(d),function(k) all(old[[k]]==d[[k]]),logical(1))))
print(vapply(c("etwfe","fixest","marginaleffects"),
             function(k) as.character(packageVersion(k)),character(1)))
```

    ##           etwfe          fixest marginaleffects
    ##         "0.6.2"        "0.14.2"        "0.32.0"

``` r
print(with(d,tapply(count,list(first_treat,treated),mean)))
```

    ##      FALSE     TRUE
    ## 0 6.153333       NA
    ## 3 3.725000 10.69500
    ## 4 4.290000 11.47333
    ## 5 4.797500 13.17500

``` r
print(with(d,tapply(exp(unit_fe),first_treat,mean)))
```

    ##        0        3        4        5
    ## 1.045883 1.057361 1.011259 1.044105

``` r
print(c(observations=nrow(d),treated=sum(d$treated),zeros=sum(d$count==0),
        smallest_unit_total=min(rowsum(d$count,d$id))))
```

    ##        observations             treated               zeros smallest_unit_total
    ##                2400                 900                  34                  14

## Two targets

We condition first on the 400 realized intercepts. Then we integrate
them out using $E[\exp(\alpha_i)]=\exp(0.045)$. The log trend is common
in both calculations. On the level scale the realized cohort averages of
$\exp(\alpha_i)$ differ. Equal untreated paths on that scale hold after
integrating over the unit effects.

``` r
p <- countCells(d)
m0 <- with(d,exp(1+.2*year+unit_fe))
population <- with(d,exp(1+.2*year+.045))
r <- p$ix[,1]
summaries <- function(v) {
  cell <- drop(crossprod(p$W,v))[r]
  cell[p$event<0] <- 0
  drop(crossprod(p$M,cell))
}
target <- summaries(m0*expm1(.4))
integrated <- summaries(population*expm1(.4))
print(c(multiplier=exp(.4),conditional_baseline=mean(m0[d$treated]),
        conditional_ATT=unname(target[1]),population_ATT=unname(integrated[1])))
```

    ##           multiplier conditional_baseline      conditional_ATT
    ##             1.491825             7.649337             3.762133
    ##       population_ATT
    ##             3.789560

``` r
stopifnot(abs(target[1]-mean(m0[d$treated])*expm1(.4))<1e-12)
```

## The four means in each comparison

For cohort $g$ let $b=g-1$. The never-treated row is indexed by zero. We
estimate the untreated mean with $\bar Y_{gb}\bar Y_{0t}/\bar Y_{0b}$.
Subtract it from $\bar Y_{gt}$ to get the count effect. Divide instead
to get the incidence rate ratio. We use each unit's residual divided by
its cell size as its contribution to a cell mean. We differentiate the
comparisons, sum within unit and then form the cross-products. This
retains the covariance from shared controls and baseline dates.

``` r
z <- responseFit(d,p)
tab <- p$tab[r,]
tab$observed <- z$m[r]
tab$untreated <- z$mu0
tab$effect <- z$effect
tab$ratio <- exp(z$b)
tab$true_effect <- drop(crossprod(p$W,m0*expm1(.4)*d$treated))[r]
print(round(tab,5),row.names=FALSE)
```

    ##  g t observed untreated   effect   ratio true_effect
    ##  3 1     3.36   3.09409  0.26591 1.08594     0.00000
    ##  3 2     4.09   4.09000  0.00000 1.00000     0.00000
    ##  3 3     7.76   5.31797  2.44203 1.45920     2.57576
    ##  3 4     9.12   6.22686  2.89314 1.46462     3.14604
    ##  3 5    11.64   7.98662  3.65338 1.45744     3.84258
    ##  3 6    14.26   8.98253  5.27747 1.58753     4.69333
    ##  4 1     3.34   2.96145  0.37855 1.12782     0.00000
    ##  4 2     4.44   3.91467  0.52533 1.13419     0.00000
    ##  4 3     5.09   5.09000  0.00000 1.00000     0.00000
    ##  4 4     9.38   5.95993  3.42007 1.57384     3.00886
    ##  4 5    11.61   7.64425  3.96575 1.51879     3.67504
    ##  4 6    13.43   8.59747  4.83253 1.56209     4.48870
    ##  5 1     3.44   3.08571  0.35429 1.11481     0.00000
    ##  5 2     4.53   4.07893  0.45107 1.11059     0.00000
    ##  5 3     5.01   5.30357 -0.29357 0.94465     0.00000
    ##  5 4     6.21   6.21000  0.00000 1.00000     0.00000
    ##  5 5    11.39   7.96500  3.42500 1.43001     3.79440
    ##  5 6    14.96   8.95821  6.00179 1.66998     4.63449

``` r
out <- cbind(z$summary,target,integrated)
out$lower <- out$estimate-qnorm(.975)*out$se
out$upper <- out$estimate+qnorm(.975)*out$se
stopifnot(max(abs(unlist(out["e-1",])))<1e-12)
out["e-1",] <- c(0,NA,0,0,NA,NA)
print(round(out,6))
```

    ##     estimate       se   target integrated     lower    upper
    ## ATT 3.990129 0.329745 3.762133   3.789560  3.343841 4.636417
    ## e-4 0.354286 0.304253 0.000000   0.000000 -0.242039 0.950610
    ## e-3 0.414808 0.252988 0.000000   0.000000 -0.081040 0.910657
    ## e-2 0.165889 0.190842 0.000000   0.000000 -0.208155 0.539932
    ## e-1 0.000000       NA 0.000000   0.000000        NA       NA
    ## e0  3.095702 0.292532 3.126341   3.153952  2.522349 3.669055
    ## e1  4.286892 0.333853 3.818521   3.852245  3.632551 4.941232
    ## e2  4.242954 0.515184 4.165637   4.222210  3.233212 5.252696
    ## e3  5.277470 0.814705 4.693333   4.643030  3.680679 6.874262

``` r
lead <- paste0("e",-4:-2)
stat <- function(m,V) drop(crossprod(m,solve(V,m)))
W <- stat(out[lead,"estimate"],z$V[lead,lead])
print(c(Wald=W,df=3,asymptotic_p=pchisq(W,3,lower.tail=FALSE)))
```

    ##         Wald           df asymptotic_p
    ##    2.8606244    3.0000000    0.4136171

We set the effect at the reference date to zero. For the three earlier
leads we can’t reject the joint null at 5% using the large sample
chi-squared approximation. We still don’t see what would have happened
after treatment without it. Notice the drop in the estimated effect from
horizon one to two. We made the true count effects increase over all
four horizons. Even with the same rate ratio in the population we can
get different estimates when we fit the ratios separately.

## Package and unit intercept checks

We refit the book specification. As an additional check on the logit
formula, we also fit the indicator of at least six counts. This
threshold gives an interior proportion in all 24 cells. We make no
causal assumption on the log odds of this derived outcome. We compare
the two direct calculations to `etwfe` and `emfx`. We separately replace
cohort intercepts by unit intercepts for Poisson. Four processes each
use one thread.

``` r
binary <- responseFit(d,p,TRUE)
jobs <- list(function() packageResponse(d,p,z),
             function() packageResponse(d,p,binary,TRUE),
             function() unitResponse(d,p,z),
             function() linearResponse(d))
runs <- parallel::mclapply(jobs,function(f) f(),mc.cores=4,mc.set.seed=FALSE)
for (x in runs) if (inherits(x,"try-error")) stop(x)
a <- runs[[1]]
errors <- rbind(Poisson=a$err,Logit=runs[[2]]$err)
diag_error <- rbind(Poisson=a$diag,Logit=runs[[2]]$diag)
print(signif(errors,4))
```

    ##              mean      coef      vcov    margin        se
    ## Poisson 8.091e-13 2.824e-13 1.931e-10 9.992e-13 1.779e-07
    ## Logit   2.276e-13 7.880e-12 2.604e-06 2.390e-13 1.042e-08

``` r
print(signif(diag_error,4))
```

    ##         last_weight covariance_at_mean covariance_at_last
    ## Poisson   6.002e-08          3.483e-15          4.055e-15
    ## Logit     1.114e-07          4.994e-12          5.053e-14

``` r
print(a$att[c("estimate","std.error","conf.low","conf.high")])
```

    ##   estimate std.error conf.low conf.high
    ## 1 3.990129 0.3297447 3.343841  4.636417

``` r
print(runs[[3]])
```

    ##      profile  coefficient       effect          ATT
    ## 4.209966e-13 2.983724e-15 3.019807e-14 3.990129e+00

``` r
derivative <- c(Poisson=checkDerivative(d,p,z),Logit=checkDerivative(d,p,binary,TRUE))
print(derivative)
```

    ##      Poisson        Logit
    ## 2.776755e-11 1.296184e-12

``` r
stopifnot(max(derivative)<1e-8)
saved <- as.data.frame(cache(4)$mod_pois_es)
stopifnot(max(errors[,c("mean","coef","margin")])<1e-9,
          max(errors[,"se"])<1e-6,max(errors[,"vcov"])<3e-6,
          max(diag_error[,2:3])<1e-10,max(runs[[3]][1:3])<1e-9,
          abs(runs[[3]]["ATT"]-out["ATT","estimate"])<1e-10,
          max(abs(a$coef-coef(cache(1)$mod_pois)))<1e-9,
          all(a$events$event==saved$event),
          max(abs(a$events$estimate-saved$estimate))<1e-9,
          max(abs(a$events$std.error-saved$std.error),na.rm=TRUE)<1e-6,
          all(is.na(a$events$std.error)==is.na(saved$std.error)))
```

The first table gives maximum absolute errors. The coefficient
covariance uses the information at the exact fitted means. The package
uses weights from the last iteration of weighted least squares. The
second table compares the two weight vectors, then independently
reproduces the two covariance calculations using the corresponding
weights. Both apply the factor $(400/399)(2399/2376)$.

We also perturb each unit weight by $\pm 10^{-4}$, holding aggregation
weights fixed. The last diagnostic gives the largest absolute difference
between the centered numerical derivative and the analytic contribution
to any cell.

Take a person and a date. Multiply the total for that person by the
total for that date in the cohort and divide by the cohort total. We
have the fitted count. Average these predictions at each date and do it
again with the interaction turned off. We get the cohort calculation
back. Here we need positive person and cohort-date totals, a balanced
panel and no other regressors.

## Linear ETWFE after taking logs

We calculate $E[\log(1+Y)]$ at each treated and untreated Poisson mean.
We sum through count 180. The omitted expectation is bounded by
$\mu P_\mu(Y\ge180)$, below $10^{-14}$ at every mean. We apply the
[linear regression weights](../code/did_linear.R) to the resulting mean
panel. The chapter uses the default control group for this regression.
The trend term is the fitted comparison applied to untreated transformed
means.

``` r
print(round(runs[[4]],9))
```

    ##   log_parameter transformed_ATT           trend        expected        estimate
    ##     0.400000000     0.373820551    -0.001543923     0.372276628     0.380471505
    ##              se
    ##     0.031856306

``` r
savedLin <- cache(5)$mod_lin
expectedCells <- with(d,linearFit(makePanel(data.frame(id=id,t=year,
       g=first_treat,x=0,y=log1p(count))),"notyet",FALSE))$cells
labels <- paste0(".Dtreat:first_treat::",expectedCells$c,":year::",expectedCells$t)
stopifnot(max(abs(coef(savedLin)[labels]-expectedCells$estimate))<1e-9)
```

We put 0.4 on the log rate. How much do we get on the transformed
outcome? Holding the intercepts fixed we get a mean gain of 0.373821.
Add −0.001544 for the difference in realized untreated trends and we get
0.372277 for the conditional expectation of the linear estimate. In our
draw we got 0.380472. We can’t tell how often the interval covers from
one draw.