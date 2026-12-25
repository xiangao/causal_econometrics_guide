We check how the two stages in the chapter's causal forest use an
observation. We retain the 5,000 subjects from `dgp`. The five
covariates are independent uniform draws on \[0,1\]. Treatment has log
odds $-0.3+1.5X_2$. The untreated outcome is $0.5X_2$ plus independent
standard normal noise. Treatment adds $1+2X_1$. We use the 2,000 trees
and seed 16 in `causal-forest`.

## Reproducing the fitted scores

I used the same seed each time I fitted the model. The package first
predicts outcome and treatment out of bag. Then it sends the centered
responses for everybody to the causal forest. I first checked the fit
before changing anything against all three vectors of saved predictions
and the fitted projection scores.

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
X <- sample9$X
n <- nrow(X)
D <- sample9$D
Y <- sample9$Y
score <- function(d,y,q,m,a) a+(d-q)/(q*(1-q))*(y-m-a*(d-q))
weight <- function(d,q) (d-q)/(q*(1-q))
slope <- function(d,q) (2*q-1)*weight(d,q)
refit <- function(y,d,freeze=FALSE,x=X) {
  set.seed(16)
  fit <- causal_forest(x,y,d,num.trees=2000,num.threads=1,
      Y.hat=if(freeze) cf$Y.hat else NULL,
      W.hat=if(freeze) cf$W.hat else NULL)
  stopifnot(fit$seed==cf$seed)
  list(a=as.vector(predict(fit,num.threads=1)$predictions),
       m=as.vector(fit$Y.hat),q=as.vector(fit$W.hat))
}
base <- refit(Y,D)
stopifnot(max(abs(base$a-predict(cf,num.threads=1)$predictions))<1e-12,
          max(abs(base$m-cf$Y.hat))<1e-12,max(abs(base$q-cf$W.hat))<1e-12,
          all(0<base$q & base$q<1),
          max(abs(with(base,score(D,Y,q,m,a))-get_scores(cf)))<1e-12)
print(c(grf=as.character(packageVersion("grf")),seed=cf$seed))
```

    ##                grf               seed
    ##            "2.6.1" "1466967675.81689"

## One-unit outcome changes

We use subjects 1 through 6 in file order. We raise one outcome by one
and refit both stages. We then repeat the experiment holding the entire
first-stage prediction vectors fixed. All comparisons use the subject's
own out-of-bag prediction. The score also changes directly when we
increase its observed outcome. We subtract this direct term to isolate
the contribution through the fitted effect. The coefficient on an effect
change is $(2q-1)(D-q)/[q(1-q)]$.

``` r
ids <- 1:6
check <- function(i) {
  y <- Y
  y[i] <- y[i]+1
  fresh <- refit(y,D)
  fixed <- refit(y,D,TRUE)
  stopifnot(max(abs(fresh$q-base$q))<1e-12,abs(fresh$m[i]-base$m[i])<1e-12,
            abs(fixed$a[i]-base$a[i])<1e-12)
  change <- fresh$a[i]-base$a[i]
  direct <- weight(D[i],base$q[i])
  indirect <- slope(D[i],base$q[i])*change
  diff <- with(fresh,score(D[i],y[i],q[i],m[i],a[i]))-
          with(base,score(D[i],Y[i],q[i],m[i],a[i]))
  stopifnot(abs(diff-direct-indirect)<1e-12)
  c(i=i,own_mean=fresh$m[i]-base$m[i],other_means=max(abs(fresh$m[-i]-base$m[-i])),
    effect=change,fixed_effect=fixed$a[i]-base$a[i],direct=direct,indirect=indirect)
}
run <- function(f) {
  rows <- parallel::mclapply(ids,f,mc.cores=6,mc.set.seed=FALSE)
  stopifnot(all(vapply(rows,is.numeric,logical(1))))
  do.call(rbind,rows)
}
out <- run(check)
print(out,digits=6)
```

    ##      i own_mean other_means      effect fixed_effect   direct    indirect
    ## [1,] 1        0   0.0752688  0.02178045            0  1.53721  0.01007988
    ## [2,] 2        0   0.0846041 -0.00322990            0  1.59001 -0.00132423
    ## [3,] 3        0   0.0892157 -0.03271058            0  1.58460 -0.01358788
    ## [4,] 4        0   0.0777261  0.00259563            0  1.51581  0.00125677
    ## [5,] 5        0   0.0762497 -0.05164910            0 -2.47680  0.02462624
    ## [6,] 6        0   0.0815542 -0.00528601            0  2.52028  0.00275018

The `other_means` column gives the largest absolute change among the
other subjects' fitted means. The fixed run isolates the response of the
causal forest with the preprocessing held constant. A change in the full
run establishes dependence for this dataset and seed. It does not
establish an asymptotic rate.

## Reference scores excluding one or two records

To construct a reference for subject $i$, we replace its outcome and
treatment by zero before fitting. We keep its covariates as the
evaluation point and evaluate the score at its original treatment and
outcome. For fixed seed this defines a prediction rule using the other
observations and the query covariates. For the two-record comparison we
replace the entire record of $j$ by constants, including its covariates.
We use the next subject in the six-row cycle. No row is dropped, so the
randomization uses the same sample size.

``` r
masked <- function(i) {
  j <- i%%length(ids)+1L
  y <- Y
  d <- D
  y[i] <- d[i] <- 0
  one <- refit(y,d)
  x <- X
  x[j,] <- 0
  y[j] <- d[j] <- 0
  two <- refit(y,d,x=x)
  stopifnot(abs(one$q[i]-base$q[i])<1e-12,abs(one$m[i]-base$m[i])<1e-12,
            two$q[i]>0,two$q[i]<1)
  value <- function(fit) with(fit,score(D[i],Y[i],q[i],m[i],a[i]))
  gap <- value(base)-value(one)
  drop <- value(one)-value(two)
  stopifnot(abs(gap-slope(D[i],base$q[i])*(base$a[i]-one$a[i]))<1e-12)
  c(i=i,j=j,actual_minus_one=gap,one_minus_two=drop)
}
pairs <- run(masked)
print(pairs,digits=6)
```

    ##      i j actual_minus_one one_minus_two
    ## [1,] 1 2       0.01027418    -0.0848155
    ## [2,] 2 3      -0.00892021    -0.0510270
    ## [3,] 3 4      -0.00241346    -0.0266410
    ## [4,] 4 5       0.00524835    -0.0216373
    ## [5,] 5 6      -0.01761312     0.1670026
    ## [6,] 6 1      -0.01064088     0.1619140

Subtract either way and the oracle score drops out. I used these six
ordered pairs to show what the terms in the proof look like. I haven’t
summed over all the pairs or averaged over training samples. We still
don’t know if we have the stability and drift rates we need for this
package.