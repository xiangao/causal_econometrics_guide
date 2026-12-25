We check Equation 12 in `did.qmd` at book commit `9068c14` against [Xu
(2026), pp. 60--62](https://doi.org/10.1257/pandp.20261108), the local R
vignette and the additive Julia port. We use the [original replication
inputs](https://zenodo.org/records/7093061) for municipality outcomes
and borders. The chapter's two-period example contains an unspecified
panel and is marked `eval = FALSE`. We run that estimator on each actual
two-period comparison in the vignette.

Say two of my neighbors are on the list. Then I have high exposure. So
does any municipality with at least two neighbors on the list. To get a
direct effect we compare adopting with staying off the list, holding
this exposure fixed. At a given covariate profile we use the treated
cohort at that exposure for the conditional effect. Whose covariates do
we average over in Equation 12? Everybody’s in the risk set. The choice
matters if effects differ across profiles.

## Reproducing the panel

I used the vignette to build the panel, installing the local R package
in a temporary library. To pass the very same binary numbers from the [R
calculations](../code/did_spatial.R) to the [Julia
comparison](../code/did_spatial.jl) I wrote out 17 significant digits. I
left both package sources alone.

``` r
library(haven)
library(readxl)
library(dplyr)
root <- file.path(path.expand("~"),"projects")
rroot <- file.path(root,"software","didint")
jroot <- file.path(root,"software","DidInterference.jl")
version <- function(path) {
  stopifnot(length(system2("git",c("-C",path,"status","--porcelain"),stdout=TRUE))==0)
  system2("git",c("-C",path,"rev-parse","HEAD"),stdout=TRUE)
}
stopifnot(version(rroot)=="7c411f4b21a24cc7b920708eb1b0a958c78a68b5",
          version(jroot)=="f35933067d6254f59931f7d91fc963b2eb4794b0")
work <- tempfile("didint")
dir.create(work)
logfile <- file.path(work,"install.log")
status <- system2(file.path(R.home("bin"),"R"),c("CMD","INSTALL",
    paste0("--library=",work),rroot),stdout=logfile,stderr=logfile)
if (status) stop(paste(readLines(logfile),collapse="\n"))
library(didint,lib.loc=work)
source("../code/did_spatial.R")
basedir <- file.path(root,"data/brazil_priority_list",
                 "ReplicationPackage_OptimalTargetAmazonRainforest_final/Code_Data")
inputs <- file.path(basedir,"Build/Input",c("basicdata.dta","MunNeighbors_AML.xlsx"))
print(setNames(unname(tools::md5sum(inputs)),basename(inputs)))
```

    ##                      basicdata.dta              MunNeighbors_AML.xlsx
    ## "ad37a95a9b4d3e56dbdd9fb341f6a062" "f4c2a748b351a913097926f528d6f3be"

``` r
v <- vignettePanel(rroot,basedir)
panel <- v$panel
covs <- v$covs
print(c(R=R.version.string,didint=as.character(packageVersion("didint")),
        gmp=as.character(packageVersion("gmp")),
        Julia=system2("julia","--version",stdout=TRUE)))
```

    ##                              R                         didint
    ## "R version 4.6.2 (2026-10-29)"                        "0.0.1"
    ##                            gmp                          Julia
    ##                      "0.7.5.1"         "julia version 1.12.5"

``` r
print(with(panel,table(year,cohort)))
```

    ##       cohort
    ## year   2008 2009 2011 Inf
    ##   2002   36    7    6 404
    ##   2003   36    7    6 404
    ##   2004   36    7    6 404
    ##   2005   36    7    6 404
    ##   2006   36    7    6 404
    ##   2007   36    7    6 404
    ##   2008   36    7    6 404
    ##   2009   36    7    6 404
    ##   2010   36    7    6 404
    ##   2011   36    7    6 404

``` r
print(with(subset(panel,year==2008),table(cohort,stable=muni_ID %in% v$stable)))
```

    ##       stable
    ## cohort FALSE TRUE
    ##   2008     2   34
    ##   2009     7    0
    ##   2011     6    0
    ##   Inf    404    0

``` r
stopifnot(length(v$stable)==34,sum(panel$cohort==2008 & panel$year==2008)==36)
```

I get the same 34 municipalities as in the paper when I ask which ones
stayed on the list from 2008 through 2011. But look at whom we actually
use in the vignette. We keep all 36 first listed in 2008. Two came off
the list later. Its outcome uses 2007 forest area as the denominator in
every year. The paper describes forest area at the beginning of each
year. We preserve the vignette choices to check its implementation. The
two designs need not yield the same target.

``` r
datafile <- file.path(work,"input.tsv")
out <- file.path(work,"results.tsv")
writePanel(panel,datafile)
run <- function(i) {
  if (i<2) return(replay(panel,covs,i))
  system2("julia",c("--startup-file=no",paste0("--project=",jroot),
           "../code/did_spatial.jl",datafile,out),
          env=c("JULIA_NUM_THREADS=1","JULIA_NUM_PRECOMPILE_TASKS=1",
                "OPENBLAS_NUM_THREADS=1"))
}
jobs <- parallel::mclapply(0:2,run,mc.cores=3,mc.set.seed=FALSE)
stopifnot(identical(jobs[[3]],0L),all(vapply(jobs[1:2],is.list,logical(1))))
julia <- read.delim(out)
rows <- read.delim(paste0(out,".rows"))
coefJulia <- read.delim(paste0(out,".coef"))
print(table(unlist(lapply(jobs[1:2],function(x) x$notes))))
```

    ##
    ##                   glm.fit: fitted probabilities numerically 0 or 1 occurred
    ##                                                                           2
    ## prediction from rank-deficient fit; attr(*, "non-estim") has doubtful cases
    ##                                                                           3

## Which observations determine the estimates?

Each year we keep municipalities first listed in 2008 and those first
listed after that year, including never-listed municipalities. The
baseline is 2007 throughout. Three logit fits give the propensity of
being in the treated cohort and the two probabilities of the requested
exposure conditional on cohort status. The package requires each fitted
probability to lie strictly between 0.01 and 0.99. The column `p_only`
counts those left by applying just the paper's lower threshold to the
package's fitted treatment propensity. This is a comparison of rules at
fixed predictions.

After trimming we fit separate outcome-change regressions among treated
and control units at the requested exposure. Each has eight covariates
and an intercept. We evaluate both regressions on every retained row.
The columns `nt` and `nc` count the training observations. The rank
refers to the treated regression. We check the retained IDs against
Julia and the centered scores against the staggered R fit.

``` r
check <- function(i) {
  t <- 2008+i%%4
  g <- i%/%4
  auditCell(riskSet(panel,t),covs,t,g,rows,coefJulia)
}
cells <- parallel::mclapply(0:7,check,mc.cores=4,mc.set.seed=FALSE)
for (x in cells) if (inherits(x,"try-error")) stop(x)
tab <- do.call(rbind,lapply(cells,function(x) x$stat))
print(tab[c("g","t","risk","p_only","n","nt","nc","rank","free")],row.names=FALSE)
```

    ##  g    t risk p_only   n nt  nc rank free
    ##  0 2008  453    342 302 10 231    9    0
    ##  0 2009  446    338 109  7  70    7    1
    ##  0 2010  446    338 186  8 129    8    1
    ##  0 2011  440    334 173  8 123    8    1
    ##  1 2008  453    342 302 23  38    9    0
    ##  1 2009  446    338 109 16  16    9    0
    ##  1 2010  446    338 186 19  30    9    0
    ##  1 2011  440    334 173 11  31    9    0

``` r
print(tab[c("g","t","R","Julia","R_swapped","reverse","train_gap")],
      row.names=FALSE,digits=8)
```

    ##  g    t            R         Julia     R_swapped      reverse     train_gap
    ##  0 2008 -2.925176255  -2.925176092  -2.925176255 -2.925176255 4.9704685e-12
    ##  0 2009 -0.253918101 -10.744026002 -10.744026009 -1.620510813 2.8195224e-12
    ##  0 2010 -0.284508382  -0.234999049  -0.234999063 -0.314730432 2.1538327e-13
    ##  0 2011  0.026537572   0.089751721   0.089751722 -0.052177192 7.5317530e-13
    ##  1 2008  0.016816192   0.016821313   0.016816192  0.016816192 1.3056223e-13
    ##  1 2009  0.383399110   0.383399106   0.383399110  0.383399110 2.5024427e-13
    ##  1 2010 -0.111713632  -0.111713570  -0.111713632 -0.111713632 1.5454305e-13
    ##  1 2011 -0.113981811  -0.113981765  -0.113981811 -0.113981811 1.1821655e-12

``` r
print(subset(tab,free==1,select=c(t,R_zero,Julia_zero)),row.names=FALSE)
```

    ##     t                              R_zero                         Julia_zero
    ##  2009 nbr_forest_2007, nbr_baseline_share baseline_share, nbr_baseline_share
    ##  2010                  nbr_baseline_share                     baseline_share
    ##  2011                  nbr_baseline_share                     baseline_share

``` r
stopifnot(sum(tab$free)==3,all(tab$t[tab$free==1]==2009:2011),
          max(tab$train_gap)<1e-9,
          max(abs(tab$Julia-tab$R_swapped))<6e-6,
          max(abs(tab$R_swapped-tab$R-tab$outside_gap)[tab$free==1])<1e-8)
```

We verified rank using exact rational arithmetic on the stored doubles.
In every full-rank regression we inverted a square nine-row submatrix.
For each deficient regression we inverted a square submatrix with one
row per training observation. We then constructed a coefficient vector
$v$ satisfying $X_Tv=0$ and $\sum_i X_i v=n$, where $T$ denotes the
treated training rows and $n$ counts all retained rows. The column
`free` records whether this construction succeeded. All eight control
regressions have full rank.

Adding $s v$ to the treated regression coefficients leaves every
training residual and inverse-weight correction unchanged. It raises the
regression average by exactly $s$. Thus the three affected cell
estimates and their positively weighted aggregate can each take any real
value across least-squares solutions. This is a finite-sample property
of the chosen regressions. It does not prove that the underlying causal
parameter is unidentified.

In 2009 the seven low-exposure treated training rows span seven
dimensions. R sets the coefficients on neighbor forest and neighbor
baseline share to zero. Julia sets the coefficients on own and neighbor
baseline share to zero. Their predictions agree on the training rows to
within $3\times10^{-12}$. The column `R_swapped` keeps the R control
regression and all R propensity fits but substitutes the treated
predictions from Julia. The column `reverse` changes only the order of
the covariates passed to R.

## Aggregation and uncertainty

The packages weight each year by its retained sample size. The same
municipality can enter several years. We reconstruct the standard errors
by matching its ID, summing its contributions and then squaring. The
`diagonal` calculation omits all cross-year products. The `moving`
calculation also allows the aggregation weights to change as each
municipality is reweighted. We verify both derivatives by central
differences. We hold the nuisance fits and trimming decisions fixed.

``` r
stack <- do.call(rbind,lapply(0:1,function(g)
  stackAudit(cells[4*g+1:4],jobs[[g+1]],julia,rows,g)))
print(stack,digits=8,row.names=FALSE)
```

    ##  g units memberships             R         Julia       reverse  equal_years
    ##  0   307         770 -1.2459842350 -2.7047854409 -1.4644226261 -0.859266291
    ##  1   307         770  0.0082745508  0.0082765843  0.0082745508  0.043629965
    ##        R_se   Julia_se   diagonal     moving derivative_error
    ##  0.14744379 0.26578206 0.13911778 0.15009990    3.5436654e-12
    ##  0.33390182 0.33390346 0.32893121 0.33388742    1.5525081e-13

``` r
print(round(tab$n[1:4]/sum(tab$n[1:4]),6))
```

    ## [1] 0.392208 0.141558 0.241558 0.224675

For low exposure I got −1.2460 percentage points in R and −2.7048 in
Julia. I even get −1.4644 in R if I just reverse the order of the
covariates. For high exposure I get 0.0083 to four decimals either way.
Compare these with −1.11 and −0.83 in the paper. We have repeated the
calculation in the vignette and found where the two programs differ
numerically. We haven’t replicated the paper. The analyses differ as we
saw above.

Which set of coefficients did we use to get the standard errors? In each
case we took the solution we got as given. Checking the arithmetic won’t
tell us which prediction to use. We didn’t ask for a spatial correction
to the covariance in either case. We haven’t checked interval coverage.