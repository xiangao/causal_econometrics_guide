Suppose we cluster by firm but leave the firm means in. What changes? We
get back the published estimates, work out the population slopes and see
how often the oracle intervals cover over independent panels.

Each panel contains 200 independent firms observed in five periods. Firm
$i$ draws independent standard normals $B_i$ and $A_i$ and has intercept
$\alpha_i=1.5A_i$. Independent standard normal shocks $U_{it}$ and
$\varepsilon_{it}$ generate the measured covariate and the outcome.
Treatment draws are independent across periods conditional on the firm
variables.

$$
X_{it}=B_i+0.3U_{it},\qquad
p_i=\operatorname{logit}^{-1}(0.3B_i+0.5\alpha_i),\qquad
W_{it}\mid B_i,\alpha_i\sim\operatorname{Bernoulli}(p_i).
$$

$$
\tau_{it}=0.5+X_{it},\qquad
Y_{it}=\alpha_i+X_{it}+\tau_{it}W_{it}+\varepsilon_{it}.
$$

We set the population ATE to 0.5. In any one panel we can easily get a
different average effect.

## Reconstruct the sample

We generated the data again as in the chapter and checked every column
against the cache. Read down a column below to follow one firm over
time.

``` r
library(dplyr)
library(grf)
book <- path.expand("~/projects/books/causal_econometrics_guide")
cached <- function(label) {
  file <- Sys.glob(file.path(book,"heterogeneous-effects_cache/html",paste0(label,"_*.rdx")))
  stopifnot(length(file)==1L)
  env <- new.env()
  invisible(lazyLoad(sub("[.]rdx$","",file),env))
  env
}
data9 <- cached("panel-dgp")
raw <- cached("cf-naive")
cluster <- cached("cf-clustered")
dm <- cached("cf-demean")
src <- readLines(file.path(book,"heterogeneous-effects.qmd"))
start <- which(src=="#| label: panel-dgp")
stopifnot(length(start)==1)
end <- min(which(seq_along(src)>start & src=="```"))
replay <- new.env()
invisible(capture.output(eval(parse(text=src[(start+1):(end-1)]),replay)))
for(name in c("firm_id","W","V1_firm","unit_fe","V1","Y_panel","tau_panel"))
  stopifnot(identical(replay[[name]],data9[[name]]))
Tper <- data9$n_t
G <- data9$n_firms
M <- function(x) matrix(x,nrow=Tper)
center <- function(x) sweep(x,2,colMeans(x),"-")
W <- M(data9$W)
X <- M(data9$V1)
Y <- M(data9$Y_panel)
tau <- .5+X
D <- center(W)
R <- center(Y)
r <- center(X)
stopifnot(G==200,Tper==5,all(data9$firm_id==rep(1:G,each=Tper)),
          max(abs(center(M(data9$unit_fe))))<1e-12,
          max(abs(r-dm$df_dm$V1_dm),abs(D-dm$df_dm$W_dm),
              abs(R-dm$df_dm$Y_dm))<1e-12)
weight <- W*(1-W+D)
signal <- sum(D*center(W*tau))/sum(D^2)
stopifnot(abs(signal-weighted.mean(tau,weight))<1e-12)
print(c(realized=mean(tau),linear_signal=signal,
        nonswitching=sum(colSums(D^2)==0)))
```

    ##      realized linear_signal  nonswitching
    ##     0.5658472     0.5900963    34.0000000

``` r
print(packageVersion("grf"))
```

    ## [1] '2.6.1'

## Tree membership

If we used one observation for a firm did we use all five? For each fit
we read in the indices starting at zero for all 1,000 trees. We counted
firms with one to four rows in the draw and again in the leaves we used
for estimation. We added up across leaves within a tree since the same
firm could show up in several leaves.

``` r
forests <- list(naive=raw$cf_naive,clustered=cluster$cf_clust,within=dm$cf_fe)
forests <- lapply(forests,function(f) {f$num.threads <- 5L; f})
membership <- function(f) {
  stopifnot(length(f[["_drawn_samples"]])==1000,
            length(f[["_leaf_samples"]])==1000)
  splits <- function(rows) {
    stopifnot(!anyDuplicated(rows),all(rows>=0 & rows<G*Tper))
    size <- tabulate(rows%/%Tper+1L,G)
    sum(size>0 & size<Tper)
  }
  check <- vapply(1:1000,function(i) {
    draw <- f[["_drawn_samples"]][[i]]
    leaf <- unlist(f[["_leaf_samples"]][[i]],use.names=FALSE)
    stopifnot(all(leaf %in% draw))
    c(draw=splits(draw),leaf=splits(leaf))
  },numeric(2))
  c(draw_split_trees=sum(check[1,]>0),leaf_split_trees=sum(check[2,]>0),
    mean_firms_split=mean(check[1,]))
}
checks <- t(vapply(forests,membership,numeric(3)))
print(checks)
```

    ##           draw_split_trees leaf_split_trees mean_firms_split
    ## naive                 1000             1000          187.464
    ## clustered                0                0            0.000
    ## within                   0                0            0.000

``` r
stopifnot(all(checks[2:3,]==0),checks[1,1]>0)
```

## Reconstruct the score and standard error

We extract the out-of-bag predictions of treatment, outcome and local
slope. Write them as $q,m,a$. The reported score is

$$
a+\frac{W-q}{h}\{Y-m-a(W-q)\}.
$$

For binary treatment $h=q(1-q)$. For the demeaned treatment, `grf` 2.6.1
fits a separate regression forest to squared treatment residuals. We
reproduce it using the stored seed and 500 trees. In the clustered runs
the variance calculation sums squared within-firm totals of centered
scores, divides by the squared observation count and multiplies by
$G/(G-1)$.

``` r
stored <- rbind(raw$ate_naive,cluster$ate_clust,dm$ate_fe)
rebuild <- function(f,idx) {
  w <- f$W.orig
  y <- f$Y.orig
  q <- f$W.hat
  m <- f$Y.hat
  a <- predict(f,num.threads=5)$predictions
  stopifnot(is.null(f$sample.weights),!f$equalize.cluster.weights,
            max(abs(w-if(idx==3) D else W),abs(y-if(idx==3) R else Y),
                abs(drop(f$X.orig)-as.vector(if(idx==3) r else X)))<1e-12)
  binary <- all(w %in% 0:1)
  stopifnot(binary==(idx!=3))
  if(binary) {
    h <- q*(1-q)
  } else {
    vf <- regression_forest(f$X.orig,(w-q)^2,clusters=f$clusters,
               sample.weights=f$sample.weights,num.trees=500,ci.group.size=1,
               seed=f$seed,num.threads=5)
    h <- predict(vf,num.threads=5)$predictions
  }
  z <- a+(w-q)/h*(y-m-a*(w-q))
  stopifnot(all(h>0),max(abs(z-get_scores(f)))<1e-11)
  id <- if(idx==1) seq_along(z) else data9$firm_id
  if(idx>1) stopifnot(all(f$clusters==id-1))
  g <- length(unique(id))
  totals <- rowsum(z-mean(z),id)
  se <- sqrt(sum(totals^2)/length(z)^2*g/(g-1))
  groupSE <- sd(colMeans(matrix(z,ncol=g)))/sqrt(g)
  stopifnot(abs(se-groupSE)<1e-12,
            max(abs(c(mean(z),se)-stored[idx,]))<1e-11)
  list(z=z,q=q,m=m,a=a,h=h,summary=c(estimate=mean(z),se=se,
       row_se=sd(z)/sqrt(length(z)),firm_se=sd(colMeans(M(z)))/sqrt(G)))
}
fit <- lapply(1:3,function(i) rebuild(forests[[i]],i))
tab <- t(vapply(fit,function(f) f$summary,numeric(4)))
rownames(tab) <- names(forests)
print(round(tab,6))
```

    ##           estimate       se   row_se  firm_se
    ## naive     1.714753 0.125348 0.125348 0.161992
    ## clustered 1.746476 0.165050 0.126738 0.165050
    ## within    0.583744 0.101401 0.081754 0.101401

``` r
print(range(fit[[3]]$h))
```

    ## [1] 0.09451237 0.31483065

## Conditional moments from all 32 paths

Hold each firm's intercept and five covariates fixed. We average over
every treatment path and integrate out the independent outcome noise.
The centered variables are $r=X-\bar X$, $D=W-\bar W$ and $R=Y-\bar Y$.
With $k=p(1-p)$, the predicted moments are

$$
E[D_t]=0,\quad E[R_t]=(1+p)r_t,\quad
E[D_t^2]=\tfrac45 k,\quad
E[D_t R_t]=\tfrac45 k(\bar\tau+\tfrac34 r_t).
$$

We tried all four identities for every one of the 1,000 combinations of firm and period.

``` r
paths <- as.matrix(expand.grid(rep(list(0:1),Tper)))
center_rows <- function(x) x-rowMeans(x)
centered <- center_rows(paths)
p <- plogis(.3*M(data9$V1_firm)[1,]+.5*M(data9$unit_fe)[1,])
k <- p*(1-p)
error <- vapply(1:G,function(i) {
  h <- rowSums(paths)
  pr <- p[i]^h*(1-p[i])^(Tper-h)
  stopifnot(abs(sum(pr)-1)<1e-12)
  y <- center_rows(sweep(sweep(paths,2,tau[,i],"*"),2,X[,i],"+"))
  E <- function(a) drop(crossprod(pr,a))
  c(treat=max(abs(E(centered))),outcome=max(abs(E(y)-(1+p[i])*r[,i])),
    variance=max(abs(E(centered^2)-.8*k[i])),
    cross=max(abs(E(centered*y)-.8*k[i]*(mean(tau[,i])+.75*r[,i]))))
},numeric(4))
print(apply(error,1,max))
```

    ##        treat      outcome     variance        cross
    ## 8.326673e-17 5.689893e-16 1.665335e-16 3.330669e-16

``` r
stopifnot(max(error)<1e-12)
```

## Population averages

We use normal quadrature. For the original covariate $X=x$, the latent
covariate has mean $x/1.09$ and variance $0.09/1.09$. The normal logit
index $L$ then has standard deviation
$s=\sqrt{0.75^2+0.3^2(0.09/1.09)}$. Write $L=0.3x/1.09+sZ$. Normal
regression gives $E[\alpha\mid Z,x]=1.125Z/s$. The raw conditional
contrast is

$$
0.5+x+\frac{E[\alpha p\mid X=x]}{e(x)(1-e(x))},\qquad e(x)=E[p\mid X=x].
$$

We evaluate the numerator by conditioning on $Z$ and check it against
the integration-by-parts expression $1.125E[p(1-p)\mid X=x]$.

For the demeaned treatment, the local variance is $v=0.8E[k]$. Symmetry
makes the weighted contribution of $\bar X$ vanish conditional on $r$.
Thus the local covariance divided by the local variance is $0.5+0.75r$.
The conditional mean effect is $0.5+r$. They agree on average.

``` r
normal_rule <- function(order) {
  J <- matrix(0,order,order)
  J[row(J)==col(J)+1] <- sqrt(seq_len(order-1))
  e <- eigen(J+t(J),symmetric=TRUE)
  w <- e$vectors[1,]^2
  z <- e$values
  stopifnot(abs(sum(w)-1)<1e-12,abs(sum(w*z^2)-1)<1e-12)
  list(z=z,w=w)
}
raw_at <- function(x,rule) {
  s <- sqrt(.75^2+.3^2*.09/1.09)
  p <- plogis(outer(.3*x/1.09,s*rule$z,"+"))
  e <- drop(p%*%rule$w)
  num <- drop(p%*%(rule$w*rule$z))*1.125/s
  alt <- 1.125*drop((p*(1-p))%*%rule$w)
  stopifnot(max(abs(num-alt))<1e-10,all(num>0),all(e>0 & e<1))
  cbind(e=e,bias=num/(e*(1-e)))
}
integrate_law <- function(order) {
  rule <- normal_rule(order)
  raw <- raw_at(sqrt(1.09)*rule$z,rule)
  pi <- plogis(sqrt(.3^2+.75^2)*rule$z)
  c(raw=.5+sum(rule$w*raw[,"bias"]),within=.5,
    variance=.8*sum(rule$w*pi*(1-pi)))
}
pop <- integrate_law(64)
stopifnot(max(abs(pop-integrate_law(48)))<1e-10)
print(pop,digits=9)
```

    ##         raw      within    variance
    ## 1.499314797 0.500000000 0.174845538

``` r
v <- unname(pop["variance"])
slope <- function(r) .5+.75*r
print(cbind(r=c(-.4,0,.4),effect=.5+c(-.4,0,.4),slope=slope(c(-.4,0,.4))))
```

    ##         r effect slope
    ## [1,] -0.4    0.1   0.2
    ## [2,]  0.0    0.5   0.5
    ## [3,]  0.4    0.9   0.8

## The fitted and oracle scores

The oracle uses $q=0$, $m=1.5r$, $a=0.5+0.75r$ and $h=v$. We replace
each input in turn on the chapter sample, holding the preceding
replacements fixed. This sequential decomposition depends on the order.
We also evaluate the score error conditional on a new observation at the
same covariate and fixed working fits. Its mean is
$((a-\beta)(h-v)+q(m-1.5r)-a q^2)/h$, where $\beta=0.5+0.75r$. The
out-of-bag estimates in one sample do not establish independence or
convergence rates for those fits.

``` r
within_score <- function(D,R,r,q=0,m=1.5*r,a=slope(r),h=v) {
  a+(D-q)/h*(R-m-a*(D-q))
}
compare <- function(f) {
  q <- M(f$q)
  m <- M(f$m)
  a <- M(f$a)
  h <- M(f$h)
  fitted <- within_score(D,R,r,q,m,a,h)
  stopifnot(max(abs(fitted-f$z))<1e-12)
  drift <- ((a-slope(r))*(h-v)+q*(m-1.5*r)-a*q^2)/h
  expanded <- a+(v*slope(r)-a*v+q*m-1.5*r*q-a*q^2)/h
  stopifnot(max(abs(expanded-slope(r)-drift))<1e-12)
  print(c(fitted=mean(fitted),replace_q=mean(within_score(D,R,r,0,m,a,h)),
        then_m=mean(within_score(D,R,r,0,1.5*r,a,h)),
        then_h=mean(within_score(D,R,r,a=a)),
        oracle=mean(within_score(D,R,r)),working_mean_drift=mean(drift)))
}
compare(fit[[3]])
```

    ##             fitted          replace_q             then_m             then_h
    ##        0.583743638        0.585703906        0.584093689        0.586909343
    ##             oracle working_mean_drift
    ##        0.577245452       -0.008324389

## Intervals for independent firms

We draw 6,000 new panels from the same law. We use the population
regression functions and compare two standard errors on identical
scores. One treats all rows as independent. The other uses the 200 firm
means. For each interval we check coverage of both the score target and
the population ATE. We also estimate the coefficient of $r$ in the local
slope by the ratio of the pooled moments $E[rDR]$ and $E[r^2D^2]$.

We saved time interpolating the raw propensity and bias on a fixed grid.
We checked at the midpoints and didn’t extrapolate. We know the scores
in this experiment so we don’t fit new forests each time.

``` r
grid <- seq(-8,8,by=.002)
rule <- normal_rule(48)
lookup <- raw_at(grid,rule)
prop <- splinefun(grid,lookup[,"e"])
bias <- splinefun(grid,lookup[,"bias"])
mid <- grid[-1]-.001
stopifnot(max(abs(raw_at(mid,rule)-cbind(prop(mid),bias(mid))))<1e-9)
se_check <- function(scores) {
  c(est=mean(scores),row=sd(as.vector(scores))/sqrt(G*Tper),
    firm=sd(colMeans(scores))/sqrt(G))
}
one <- function() {
  B <- rep(rnorm(G),each=Tper)
  alpha <- rep(rnorm(G,sd=1.5),each=Tper)
  x <- B+.3*rnorm(G*Tper)
  stopifnot(max(abs(x))<8)
  w <- rbinom(G*Tper,1,plogis(.3*B+.5*alpha))
  tau <- .5+x
  y <- alpha+x+tau*w+rnorm(G*Tper)
  e <- prop(x)
  m <- x+e*tau
  a <- tau+bias(x)
  S <- M(a+(w-e)/(e*(1-e))*(y-m-a*(w-e)))
  D <- center(M(w))
  R <- center(M(y))
  r <- center(M(x))
  F <- within_score(D,R,r)
  c(se_check(S),se_check(F),sum(r*D*R),sum(r^2*D^2),
    sum(r*D^2),sum(D*R),sum(D^2))
}
runs <- parallel::mclapply(1:6,function(i) {
  set.seed(20261212+i)
  replicate(1000,one())
},mc.cores=6,mc.set.seed=FALSE)
stopifnot(all(vapply(runs,function(a) identical(dim(a),c(11L,1000L)),logical(1))))
sim <- do.call(cbind,runs)
summarize_scores <- function(j,target) {
  est <- sim[j,]
  s <- sim[(j+1):(j+2),]
  stopifnot(abs(mean(est)-target)<5*sd(est)/sqrt(length(est)))
  cbind(target,mean=mean(est),sd=sd(est),mean_se=rowMeans(s),
        score_coverage=rowMeans(rep(abs(est-target),each=2)<=1.96*s),
        ATE_coverage=rowMeans(rep(abs(est-.5),each=2)<=1.96*s))
}
result <- rbind(summarize_scores(1,unname(pop["raw"])),summarize_scores(4,.5))
rownames(result) <- c("raw rows","raw firms","within rows","within firms")
print(round(result,5))
```

    ##               target    mean      sd mean_se score_coverage ATE_coverage
    ## raw rows     1.49931 1.50203 0.15280 0.11522        0.86117      0.00000
    ## raw firms    1.49931 1.50203 0.15280 0.15409        0.95217      0.00000
    ## within rows  0.50000 0.50202 0.10774 0.08165        0.86433      0.86433
    ## within firms 0.50000 0.50202 0.10774 0.10821        0.94917      0.94917

``` r
sl <- sum(sim[7,])/sum(sim[8,])
print(c(slope=sl,pooled_intercept=(sum(sim[10,])-sl*sum(sim[9,]))/sum(sim[11,]),
        max_coverage_MCSE=.5/sqrt(ncol(sim))))
```

    ##             slope  pooled_intercept max_coverage_MCSE
    ##       0.748961397       0.501856602       0.006454972

``` r
stopifnot(all(abs(result[c(2,4),"mean_se"]/result[c(2,4),"sd"]-1)<.05))
```

We can change the standard error by clustering and still be estimating
1.49931 with the raw score. How often did the firm interval cover 0.5?
We got 0.00%. With the demeaned oracle we got 94.92% coverage of 0.5
clustering by firm. We get the population ATE after demeaning here
because of the particular symmetry and independence we put in.

## A counterexample

The equality of population averages can fail even with five periods,
overlap and conditionally independent assignments. Consider two equally
common firm types $a=0,1$. The covariate, firm intercept and treatment
effect all equal $a$ throughout the five periods. The outcome is
$2a+aW$. The treatment probabilities are $1/2$ for type zero and $1/5$
for type one. We evaluate every path again.

``` r
moments <- function(a,p) {
  k <- rowSums(paths)
  weight <- p^k*(1-p)^(Tper-k)
  y <- center_rows(2*a+a*paths)
  cbind(DR=drop(crossprod(weight,centered*y)),DD=drop(crossprod(weight,centered^2)))
}
mix <- (moments(0,.5)+moments(1,.2))/2
contrast <- mix[,"DR"]/mix[,"DD"]
stopifnot(max(abs(contrast-16/41))<1e-12)
print(c(ATE=.5,slope=unname(contrast[1])))
```

    ##       ATE     slope
    ## 0.5000000 0.3902439

Every demeaned covariate is zero. The demeaned treatment has more
variance in firms with effect zero, so their contribution to the slope
is larger. The within slope is $16/41$ and the ATE is $1/2$.
