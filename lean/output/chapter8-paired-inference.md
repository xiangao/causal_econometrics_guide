We check the interval in `paired-att-ate` and measure the contribution
of the covariance between the two estimates. We reproduce the chapter's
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
cached <- function(label) {
  path <- Sys.glob(file.path(root,"nonparametric_cache/html",paste0(label,"_*.rdx")))
  stopifnot(length(path)==1)
  objects <- new.env(parent=emptyenv())
  lazyLoad(sub("[.]rdx$","",path),objects)
  objects$aipw
}
truth <- function(w1,w2,w3,w4) {
  p <- plogis(-.4+.2*w2+.15*w3+(.2+.15*w2)*w4)
  b <- -1-.1*w1+.3*w2+.25*w3+(.2+.15*w2)*w4
  list(p=p,m=plogis(b),g=plogis(b+1))
}
stopifnot(n==1000,mean(A)==.639)
```

## The two fitted scores

We use the separate cached fits for the ATT and ATE. For the ATE we use
both reported arm probabilities. We check all arm scores against the
package and evaluate the chapter's three calculation chunks. We then
reconstruct the contrast as the difference of two numerators, reversing
the treatment label for the second. This is the identity in
`armFormula`.

``` r
aipw <- cached("npcausal7")
eval(chunk("ate-contrast-score"))
u <- aipw$nuis
stopifnot(all(u$pi_a0>0),all(u$pi_a1>0),
          max(abs(u$pi_a0+u$pi_a1-1))<1e-12)
B0 <- u$mu_a0+(1-A)*(Y-u$mu_a0)/u$pi_a0
B1 <- u$mu_a1+A*(Y-u$mu_a1)/u$pi_a1
numerator <- function(a,q,f) (a-(1-a)*q/(1-q))*(Y-f)
B <- numerator(A,u$pi_a1,u$mu_a0)-numerator(1-A,u$pi_a0,u$mu_a1)
stopifnot(max(abs(B0-aipw$ifvals[[1]]),abs(B1-aipw$ifvals[[2]]),
              abs(B-ate_score))<1e-12)
aipw <- cached("npcausal10")
invisible(eval(chunk("att-normalization")))
reported <- eval(chunk("paired-att-ate"))
S <- numerator(A,aipw$nuis$pi,aipw$nuis$mu0)
T <- mean(S)/mean(A)
v <- (S-A*T)/mean(A)
w <- B-mean(B)
stopifnot(max(abs(v-att_if),abs(w-ate_if),abs(mean(v)),abs(mean(w)))<1e-12)
print(c(max_prop_gap=max(abs(u$pi_a1-aipw$nuis$pi)),
        max_control_gap=max(abs(u$mu_a0-aipw$nuis$mu0))))
```

    ##    max_prop_gap max_control_gap
    ##    0.0005531073    0.0000000000

## The paired interval

We compute the empirical covariance with divisor $n$ as in `scoreCov`.
We apply the correction for the sample covariance before computing the
standard error. We also compute the result of omitting the cross term.

``` r
rows <- cbind(ATT=v, ATE=w)
empirical <- crossprod(scale(rows,center=TRUE,scale=FALSE))/n
weights <- c(1,-1)
se <- sqrt(drop(weights %*% empirical %*% weights)/(n-1))
independent <- sqrt(sum(diag(empirical))/(n-1))
gap_check <- T-mean(B)
rebuilt <- c(gap_check,se,gap_check-1.96*se,gap_check+1.96*se)
stopifnot(max(abs(rebuilt-reported))<1e-12,
          abs(se-sd(v-w)/sqrt(n))<1e-12,abs(se-.00598)<.000005,
          abs(gap_check+.01196)<.000005)
print(reported,digits=8)
```

    ##     difference             SE          lower          upper
    ## -0.01196429762  0.00597598806 -0.02367723421 -0.00025136103

``` r
print(empirical)
```

    ##          ATT       ATE
    ## ATT 1.082903 1.0224155
    ## ATE 1.022415 0.9976047

``` r
print(c(ATT=T,ATE=mean(B),correlation=cor(v,w),
        paired_se=se,without_covariance=independent,ratio=independent/se))
```

    ##                ATT                ATE        correlation          paired_se
    ##        0.182371586        0.194335883        0.983678998        0.005975988
    ## without_covariance              ratio
    ##        0.045635406        7.636462027

## Population comparison

I could actually try all 80,036,004 rounded profiles. I gave an endpoint
half the probability of an interior point. For each I averaged over the
four possible combinations of treatment and outcome. I kept the first
and second moments for treatment, the ATT numerator and the ATE score.
To apply the linear transformation for the two influence functions I
first had to work out the treated share and both effects in the
population.

``` r
grid <- function(j) {
  weight <- function(k) c(.5,rep(1,k-1),.5)/k
  w4 <- (0:5000)/1000
  wt <- weight(5000)
  rows <- vapply(0:4000,function(i) {
    with(truth(j%%2,j%/%2,i/1000,w4),{
      cell <- function(a,y,prob) {
        s <- (a-(1-a)*p/(1-p))*(y-m)
        b <- g-m+a*(y-g)/p-(1-a)*(y-m)/(1-p)
        w <- wt*prob
        c(A=a*sum(w),S=sum(w*s),B=sum(w*b),SS=sum(w*s*s),
          BB=sum(w*b*b),AS=a*sum(w*s),AB=a*sum(w*b),SB=sum(w*s*b))
      }
      cell(1,1,p*g)+cell(1,0,p*(1-g))+
        cell(0,1,(1-p)*m)+cell(0,0,(1-p)*(1-m))
    })
  },numeric(8))
  drop(rows %*% weight(4000))
}
mom <- Reduce("+",parallel::mclapply(0:3,grid,mc.cores=4))/4
share <- mom[["A"]]
theta <- mom[["S"]]/share
beta <- mom[["B"]]
target <- theta-beta
raw <- matrix(unname(mom[c("A","AS","AB","AS","SS","SB","AB","SB","BB")]),3,3)
means <- unname(mom[c("A","S","B")])
transform_if <- rbind(ATT=c(-theta,1,0)/share, ATE=c(0,0,1))
pop <- transform_if %*% (raw-tcrossprod(means)) %*% t(transform_if)
gap_var <- drop(weights %*% pop %*% weights)
stopifnot(abs(theta-.19619191)<1e-7, abs(beta-.20278533)<1e-7,
          abs(pop[1,1]-1.04353789)<1e-7,gap_var>0)
print(pop)
```

    ##          ATT       ATE
    ## ATT 1.043538 1.0044637
    ## ATE 1.004464 0.9950677

``` r
print(c(ATT=theta,ATE=beta,gap=target,correlation=cov2cor(pop)[1,2],
        gap_variance=gap_var,reference_se=sqrt(gap_var/n)),digits=8)
```

    ##           ATT           ATE           gap   correlation  gap_variance
    ##  0.1961919131  0.2027853258 -0.0065934128  0.9857205573  0.0296782218
    ##  reference_se
    ##  0.0054477722

## Decomposition of the error on this draw

We evaluate both oracle scores on the original subjects. In the gap, the
change due to fitting the ATE enters with a minus sign. We also retain
the product of the treated share error and the ATT estimation error from
`Study.linearize`.

``` r
law <- truth(w1,w2,w3,w4)
S0 <- numerator(A,law$p,law$m)
Btrue <- S0-numerator(1-A,1-law$p,law$g)
terms <- c(oracle=mean((S0-A*theta)/share-(Btrue-beta)),
           att_fit=mean(S-S0)/share, negative_ate_fit=-mean(B-Btrue),
           denominator=(share-mean(A))*(T-theta)/share)
stopifnot(abs(sum(terms)-(gap_check-target))<1e-12)
print(c(terms,total=sum(terms)))
```

    ##           oracle          att_fit negative_ate_fit      denominator
    ##    -0.0017798572     0.0052783574    -0.0085297181    -0.0003396669
    ##            total
    ##    -0.0053708848

How much would I be off if I forgot I had estimated both effects on the
same people? I’d multiply the standard error by 7.64. I got -0.011964
for the difference with a paired standard error of 0.005976. For 1,000
people I get 0.005448 from the population influence variance. With one
sample I can’t tell how fast the regressions converge or how often the
interval covers.