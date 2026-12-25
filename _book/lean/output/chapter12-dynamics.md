We check Equations 13--15 of `did.qmd` at book commit `9068c14`. The
book's `tvhte_demo` chunk uses an unspecified panel and has
`eval = FALSE`. We supply simulated data. We use [Botosaru and Liu
(2025)](https://arxiv.org/pdf/2509.13698) for the model and [Botosaru
and Liu (2026), pp. 71--73](https://doi.org/10.1257/pandp.20261110) for
homogeneous feedback. The local [R calculations](../code/did_dynamic.R)
and [Julia comparison](../code/did_dynamic.jl) use the checked-out
packages without changing them.

``` r
source("../code/did_dynamic.R")
root <- path.expand("~/projects/software")
rp <- file.path(root, "tvhte")
jp <- file.path(root, "TVHTE.jl")
revision <- function(path) {
  stopifnot(length(system2("git",c("-C",path,"status","--porcelain"),stdout=TRUE)) == 0)
  system2("git", c("-C", path, "rev-parse", "HEAD"), stdout = TRUE)
}
stopifnot(revision(rp) == "49320b7b931156441a90bdad9d501e80e6408d4a",
          revision(jp) == "165d01a42f1a889c33654fdd488a2416d93a1ccc")
lib <- tempfile()
dir.create(lib)
status <- system2(file.path(R.home("bin"), "R"),
                  c("CMD","INSTALL",paste0("--library=",lib),rp),
                  stdout = TRUE, stderr = TRUE)
stopifnot(is.null(attr(status, "status")))
library(tvhte, lib.loc = lib)
print(c(R.version.string, system2("julia","--version",stdout=TRUE),
        tvhte = revision(rp), TVHTE.jl = revision(jp)))
```

    ##
    ##             "R version 4.6.2 (2026-10-29)"
    ##
    ##                     "julia version 1.12.5"
    ##                                      tvhte
    ## "49320b7b931156441a90bdad9d501e80e6408d4a"
    ##                                   TVHTE.jl
    ## "165d01a42f1a889c33654fdd488a2416d93a1ccc"

## A lead with no anticipation

We observe three equally sized groups at dates 1, 2 and 3. They adopt at
2, at 3 or never. Every untreated outcome is zero. The two adoption
effects are $A$ and $B$. The early cohort's next total is $L$. We fit
group and date indicators and event times $-2,0,1$, omitting $-1$. We
compare every fitted coefficient and all nine lead weights with [the
exact solution](../oracle-clt/ProfileInference/EventExample.lean).

``` r
print(rbind(lead_example(1,1,1.1),lead_example(1,2,1.1),
            lead_example(1,2,10),lead_example(2,1,1.1)))
```

    ##      A B    L          lead impact  lag
    ## [1,] 1 1  1.1 -8.326673e-17    1.0  1.1
    ## [2,] 1 2  1.1 -4.000000e-01    1.5  1.2
    ## [3,] 1 2 10.0 -4.000000e-01    1.5 10.1
    ## [4,] 2 1  1.1  4.000000e-01    1.5  1.0

The fitted lead is $2(A-B)/5$. Changing $L$ leaves it unchanged. No
comparison of untreated trends could explain this lead. Repeating all
nine cells equally often multiplies the objective by a positive constant
and leaves the minimizers unchanged.

## Persistence and selection

Suppose I told you the total effect at each date. Could you tell me how
much persistence I put in the outcome and how much in the increments?
First we use the three increments given in the book. Then we start the
increment at one and set all the subsequent innovations to zero. We
interchange the two persistence coefficients. We also try the formula
for equal roots, even when both are zero.

``` r
x <- matrix(c(1,.6,.2),1)
print(propagate(.5,x))
```

    ##      [,1] [,2] [,3]
    ## [1,]    1  1.1 0.75

``` r
e <- matrix(c(1,rep(0,12)),1)
for (r in c(-.5,0,.5,.6,1)) for (d in c(-.5,0,.5,.6,1)) {
  total <- propagate(r, propagate(d,e))
  closed <- if (r == d) (1:13)*r^(0:12) else (r^(1:13)-d^(1:13))/(r-d)
  stopifnot(max(abs(total - propagate(d, propagate(r,e)))) < 1e-12,
            max(abs(total - closed)) < 1e-12)
}
paths <- rbind(propagate(.6,e),propagate(.5,e),propagate(.5,propagate(.6,e)))
rownames(paths) <- c("first","second","common_total")
print(paths[,1:4])
```

    ##              [,1] [,2] [,3]  [,4]
    ## first           1  0.6 0.36 0.216
    ## second          1  0.5 0.25 0.125
    ## common_total    1  1.1 0.91 0.671

``` r
paths[1:2,4:13] <- 0
tails <- rbind(propagate(.5,paths[1,,drop=FALSE]),propagate(.6,paths[2,,drop=FALSE]))
stopifnot(max(abs(tails[,1:3] - rep(paths[3,1:3], each=2))) < 1e-12)
colnames(tails) <- paste0("k",0:12)
print(cbind(tails[,1:4],ratio=tails[,4]/tails[,3]))
```

    ##        k0  k1   k2    k3 ratio
    ## first   1 1.1 0.91 0.455   0.5
    ## second  1 1.1 0.91 0.546   0.6

I get two different structural paths and exactly the same totals for as
long as I keep both recursions going. Knowing the outcome lag would
settle the question. So would seeing what happens after the increments
stop if we knew when they stopped.

When selection treats the unit with baseline $1$ and leaves the unit
with baseline $-1$ untreated, let the untreated follow-up be $r$ times
baseline. For an adoption effect of one, the difference in changes is
$1+2(r-1)$. Separately, with no selection and two independent units with
unit-variance shocks, let $c$ be the serial correlation. We evaluate the
variance of the two-period contrast directly.

``` r
print(t(vapply(c(-.5,0,.5,1), function(corr) {
  w <- c(-1,1,1,-1)
  V <- kronecker(diag(2),matrix(c(1,corr,corr,1),2))
  v <- drop(crossprod(w,V %*% w))
  stopifnot(v == 4*(1-corr))
  c(correlation=corr, variance=v, diagonal_only=sum(w^2*diag(V)))
}, numeric(3))))
```

    ##      correlation variance diagonal_only
    ## [1,]        -0.5        6             4
    ## [2,]         0.0        4             4
    ## [3,]         0.5        2             4
    ## [4,]         1.0        0             4

## Paired feedback paths

Now let yesterday’s outcome affect today’s covariate. What do we get
when we run the two simulators? We follow 600 units for eight dates. We
have 200 adopting at 3, 200 at 5 and 200 never adopting. I drew the
starting outcome and covariate independently from the standard normal. I
drew the intercept and initial increment together from a bivariate
normal with means zero and one, both standard deviations 0.5 and
correlation 0.4. I used an AR(1) with coefficient 0.7 for the increment
through horizon two and put in zeros afterwards. I used independent
normal innovations with standard deviations 1 for the outcome, 0.4 for
the covariate and 0.3 for the increment. The other equations are

$$
X_t=0.2+0.3Y_{t-1}+0.5X_{t-1}+\eta_t,\qquad
Y_t=0.5Y_{t-1}+\alpha+D_t+0.4X_t+U_t.
$$

Here $D_t$ is the active increment. We fit both models in R. The joint
simulator uses a single Gaussian distribution for the intercept and
initial increment across all cohorts. The fitted feedback rule has no
separate treatment regressor.

``` r
s <- simulate_tvhte(N=600, T=8, t0=rep(c(3,5,Inf),200), J=2,
  rho_Y=.5, rho_delta=.7, sigma_U=1, sigma_eps=.3, mu_alpha=0, mu_delta0=1,
  sigma_alpha=.5, sigma_delta0=.5, cor_alpha_delta=.4, beta=.4,
  feedback_gamma=c(.2,.3,.5,.4), seed=123)
fit <- tvhte(s$Y,s$Y0,t0=s$t0,J=s$J,X=s$X,compute_se=FALSE)
fb <- fit_feedback(s$Y,s$Y0,s$X,s$X0)
stopifnot(fit$convergence == 0)
print(round(c(unlist(fit$theta),beta=unname(fit$beta),fb$coef),5))
```

    ##      rho_Y  rho_delta   sigma_U2 sigma_eps2       beta  intercept    gamma_Y
    ##    0.52193    0.65921    1.01229    0.06565    0.34251    0.19616    0.30075
    ##    gamma_X
    ##    0.49649

We draw 1,000 new units in four batches. Each unit starts with zero
outcome and covariate. We pair adoption at 3 with never adopting,
holding the random draws fixed. We repeat after removing the outcome lag
from the covariate rule. Both arms now share the same covariate path. By
additivity any such common path gives the same direct difference. We
check this by removing both lag coefficients as in
`vignettes/illustrative.Rmd`. The covariate still varies with the
innovation.

I saved the draws so I could calculate each unit’s increments again and
run them through the filter. This should give me the direct difference.
What is left over should be the slope in the outcome equation times the
filtered change in the covariate. We also try the second order recursion
from
[EventFeedback.lean](../oracle-clt/ProfileInference/EventFeedback.lean).

``` r
runs <- parallel::mclapply(904:907, function(seed) paired(fit,fb,seed),
                           mc.cores=4, mc.set.seed=FALSE)
stopifnot(all(vapply(runs,is.list,logical(1))))
print(signif(apply(do.call(rbind,lapply(runs, "[[", "error")),2,max),3))
```

    ##        direct      feedback decomposition       reduced
    ##      1.78e-15      1.39e-15      2.66e-15      1.67e-15

``` r
means <- Reduce("+",lapply(runs,"[[","means"))/length(runs)
print(round(cbind(date=1:8,means),5))
```

    ##      date increment  direct indirect   total      dx
    ## [1,]    1   0.00000 0.00000  0.00000 0.00000 0.00000
    ## [2,]    2   0.00000 0.00000  0.00000 0.00000 0.00000
    ## [3,]    3   0.93419 0.93419  0.00000 0.93419 0.00000
    ## [4,]    4   0.62121 1.10879  0.09623 1.20502 0.28096
    ## [5,]    5   0.41412 0.99282  0.22213 1.21496 0.50191
    ## [6,]    6   0.00000 0.51818  0.32644 0.84462 0.61459
    ## [7,]    7   0.00000 0.27045  0.36189 0.63235 0.55916
    ## [8,]    8   0.00000 0.14116  0.34910 0.49026 0.46780

``` r
j <- 3 + fit$J
ratios <- c(direct=means[j+1,"direct"]/means[j,"direct"],
  raw=means[j+1,"total"]/means[j,"total"],
  adjusted=(means[j+1,"total"]-fit$beta[1]*means[j+1,"dx"])/means[j,"total"])
names(ratios) <- c("direct","raw","adjusted")
stopifnot(max(abs(ratios[c(1,3)] - fit$theta$rho_Y)) < 1e-12)
print(round(ratios,5))
```

    ##   direct      raw adjusted
    ##  0.52193  0.69519  0.52193

Take the first date after we stop the increments. If we use just the
direct effects in the ratio we get the fitted lag coefficient on the
outcome. Try it with the totals. We have picked up the response through
the covariate in the current period too. Subtract the mean change in the
covariate times its slope from the numerator and we get back the same
lag coefficient. We have to know when the increments stop and we can’t
have zero in the denominator.

To see if I get the same answer in Julia I sent over the R data and the
fitted structural parameters. I used the same data for the feedback
regression and its residual standard deviation. For the 250 pairs of
paths I let Julia do its own drawing. I checked each recursion against
the innovations actually used in it. I didn’t try to match the random
numbers across languages or estimate the structural parameters a second
time in Julia.

``` r
port_check(s,fit,fb,jp)
```

    ## Julia maximum errors, feedback fit / X path / Y path = 6.66e-16 / 7.22e-16 / 1.51e-15

What have we checked? We called the estimators and checked how we
calculated the paths and where we ended the window. We still have the
questions of structural identification, consistency with the Gaussian
working likelihood and whether we can do better than the empirical Bayes
predictor.