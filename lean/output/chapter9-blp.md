We reconstruct the six coefficients and standard errors in the R book's
`blp` example. We compare the fitted scores with the scores formed from
the generating regressions. The sample contains 5,000 independent
subjects. We draw five independent uniform covariates on \[0,1\]. Given
the covariates, treatment is Bernoulli with log odds $-0.3+1.5X_2$. The
untreated outcome is $0.5X_2+\varepsilon$ with independent standard
normal noise. Treatment adds $1+2X_1$. The projection on an intercept
and the five covariates therefore has coefficients $(1,2,0,0,0,0)$.

## Data and scores

We use the cached causal forest so that the out-of-bag predictions
correspond to the fitted table. We independently reproduce the
observations from the chapter source and verify the match. For a
predicted effect $a$, propensity $q$ and overall outcome mean $m$, the
arm means are $m-qa$ and $m+(1-q)a$. We check the residual formula in
`grf` against the augmented score and the package output.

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
saved <- cached("blp")$blp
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
print(vapply(c("grf","sandwich","lmtest"),
             function(p) as.character(packageVersion(p)),character(1)))
```

    ##      grf sandwich   lmtest
    ##  "2.6.1"  "3.1.3" "0.9.40"

``` r
a <- predict(cf,num.threads=4)$predictions
q <- as.vector(cf$W.hat)
m <- as.vector(cf$Y.hat)
s <- a + (D-q)/(q*(1-q))*(Y-m-a*(D-q))
f <- m-q*a
g <- m+(1-q)*a
dr <- g-f+D*(Y-g)/q-(1-D)*(Y-f)/(1-q)
stopifnot(all(q>0 & q<1),max(abs(s-dr))<1e-12,
          max(abs(s-get_scores(cf)))<1e-12)
print(c(min_q=min(q),max_q=max(q),max_difference=max(abs(s-dr))))
```

    ##          min_q          max_q max_difference
    ##   3.308671e-01   8.394037e-01   3.552714e-15

## The six fitted rows of the table

The rows of $Z$ include the intercept. We use the inverse of the average
Gram matrix. We divide by $n$ when forming the hat diagonal. The HC3
correction divides each residual by one minus its leverage before
squaring. With one subject per cluster and constant observation weights,
the two cluster count factors in `sandwich::meatCL` cancel. We check the
entire covariance matrix. The printed two-sided tests use $n-6$ residual
degrees of freedom.

``` r
Z <- cbind("(Intercept)"=1,X)
G <- crossprod(Z)/n
B <- solve(G)
b <- drop(B %*% crossprod(Z,s))/n
W <- Z %*% B
h <- rowSums(W*Z)/n
r <- s-drop(Z%*%b)
HC3 <- W*(r/(1-h))
se <- sqrt(colMeans(HC3^2)/n)
V <- crossprod(HC3)/n^2
fit <- lm(s ~ X)
V.package <- sandwich::vcovCL(fit,cluster=seq_len(n),type="HC3")
stat <- b/se
pv <- 2*pt(-abs(stat),df=n-ncol(Z))
tab <- cbind(b,se,stat,pv)
stopifnot(max(abs(tab-saved))<1e-11,max(abs(V-V.package))<1e-12,
          max(abs(crossprod(Z,r)/n))<1e-12,abs(sum(h)-6)<1e-12,
          all(h>=0 & h<1),attr(saved,"df")==n-6)
print(tab,digits=7)
```

    ##                       b        se       stat           pv
    ## (Intercept)  1.06525002 0.1210429  8.8005971 1.845992e-18
    ## X1           2.01884817 0.1047473 19.2735027 6.717304e-80
    ## X2          -0.05261745 0.1073963 -0.4899373 6.241998e-01
    ## X3          -0.04163081 0.1034436 -0.4024495 6.873704e-01
    ## X4           0.04289966 0.1062450  0.4037806 6.863913e-01
    ## X5          -0.12001500 0.1050705 -1.1422331 2.534119e-01

``` r
print(c(max_hat=max(h),coef_error=max(abs(b-saved[,1])),
        se_error=max(abs(se-saved[,2])),cov_error=max(abs(V-V.package))))
```

    ##      max_hat   coef_error     se_error    cov_error
    ## 2.799874e-03 2.486900e-14 4.302114e-16 2.029626e-16

## Oracle comparison

Write $p$ for the generating propensity. The oracle score is the true
effect plus $u=(D-p)\varepsilon/[p(1-p)]$. We compute the two
approximation errors in `Model.Approx`. The first is a vector of scaled
cross-moments between columns and score changes. The second is the
empirical mean squared score change.

``` r
p <- replay$ps
tau <- replay$tau
noise <- replay$Y0-.5*X[,2]
u <- (D-p)*noise/(p*(1-p))
oracle <- tau+u
truth <- c(1,2,rep(0,4))
stopifnot(max(abs(drop(Z%*%truth)-tau))<1e-12)
shift <- drop(crossprod(Z,s-oracle))/sqrt(n)
mse <- mean((s-oracle)^2)
bo <- drop(B%*%crossprod(Z,oracle))/n
print(cbind(truth,oracle=bo,fitted=b,shift),digits=6)
```

    ##             truth     oracle     fitted       shift
    ## (Intercept)     1  1.0814949  1.0652500  0.00968368
    ## X1              2  1.9968036  2.0188482  0.13552561
    ## X2              0 -0.0514197 -0.0526175 -0.00177548
    ## X3              0 -0.0535425 -0.0416308  0.07323915
    ## X4              0  0.0445260  0.0428997 -0.00379748
    ## X5              0 -0.1214679 -0.1200150  0.01224091

``` r
print(c(mse=mse,score_rmse=sqrt(mse)))
```

    ##        mse score_rmse
    ##  0.1004642  0.3169610

What changes if we use the sample inverse? For each coefficient we
started with the oracle influence sum with the population inverse,
changed just the inverse and then put in the fitted score. This way we
can distinguish both changes in the proof from sampling variation.

``` r
G0 <- matrix(.25,6,6)
diag(G0) <- 1/3
G0[1,] <- G0[,1] <- .5
G0[1,1] <- 1
B0 <- diag(rep(12,6))
B0[1,] <- B0[,1] <- -6
B0[1,1] <- 16
stopifnot(max(abs(B0%*%G0-diag(6)))<1e-12)
cross <- drop(crossprod(Z,u))/sqrt(n)
lead <- drop(B0%*%cross)
design <- drop((B-B0)%*%cross)
scores <- drop(B%*%shift)
lhs <- sqrt(n)*(b-truth)
stopifnot(max(abs(lhs-lead-design-scores))<1e-10,
          max(abs(sqrt(n)*(b-bo)-scores))<1e-10)
print(cbind(lhs,lead,design,scores),digits=6)
```

    ##                  lhs        lead     design     scores
    ## (Intercept)  4.61387  5.92352466 -0.1609656 -1.1486858
    ## X1           1.33277 -0.00858281 -0.2174364  1.5587861
    ## X2          -3.72062 -3.78206904  0.1461473 -0.0846939
    ## X3          -2.94374 -4.01582365  0.2297942  0.8422866
    ## X4           3.03346  3.07997725  0.0684853 -0.1149988
    ## X5          -8.48634 -8.68019909  0.0911226  0.1027346

## Population standard errors at the chapter sample size

The conditional variance of $u$ is $1/p+1/(1-p)$. The slope weights are
$12X_j-6$. Their mean square is 12. Only the weight for the second slope
depends on the treatment predictor $X_2$. The intercept weight is
$1-6\sum_{j=1}^5(X_j-1/2)$. Its conditional second moment given $X_2=x$
is $(4-6x)^2+12$. We integrate over $X_2$ and divide the limiting
variances by 5,000.

``` r
value <- function(w) integrate(function(x) {
  e <- plogis(-.3+1.5*x)
  w(x)*(1/e+1/(1-e))
},0,1,rel.tol=1e-12)$value
common <- value(function(x) 12)
v <- c(value(function(x) (4-6*x)^2+12),common,
       value(function(x) (12*x-6)^2),rep(common,3))
IF <- (Z%*%B0)*u
stopifnot(max(abs(IF[,2]-(12*X[,1]-6)*u))<1e-12)
print(cbind(population=sqrt(v/n),oracle=sqrt(colMeans(IF^2)/n),
            HC3=se,row_mse=colMeans((HC3-IF)^2)),digits=6)
```

    ##             population   oracle      HC3 row_mse
    ## (Intercept)   0.118101 0.122065 0.121043 1.68461
    ## X1            0.102979 0.104141 0.104747 1.44233
    ## X2            0.104967 0.105895 0.107396 1.42243
    ## X3            0.102979 0.102044 0.103444 1.23397
    ## X4            0.102979 0.105539 0.106245 1.40561
    ## X5            0.102979 0.104228 0.105070 1.31107

Read across from the large sample answer evaluated at our sample size to
the oracle on the data we drew to HC3 with the forest we fitted. We also
compared the fitted influence with the oracle one row at a time in the
last column. This is just one draw. We haven’t checked convergence of
the score errors or how often we cover with the forest intervals.