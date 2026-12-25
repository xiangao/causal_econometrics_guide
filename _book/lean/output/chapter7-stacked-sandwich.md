We reproduce the unclustered asymptotic standard error in the
`lm-weightit` chunk of `matching.qmd`. We check how the calculation
responds to errors in the tilt and both arm regressions. We then isolate
the effect of finite differences in a six-record population.

## Equations used by WeightIt

I used the 614 observations in MatchIt with treatment and earnings in
1978. I put in age, schooling, race, marriage, no degree and earnings in
1974 and 1975 and interacted all of them with treatment. I kept the 185
treated observations I averaged over fixed when calculating the
contrast. I used one for all base and sampling weights.

    library(MatchIt)
    library(WeightIt)
    print(sapply(c("MatchIt","WeightIt","Rmpfr"),function(x) as.character(packageVersion(x))))

    ##  MatchIt WeightIt    Rmpfr
    ##  "4.7.2"  "2.0.0"  "1.1.2"

    f <- treat ~ age+educ+race+married+nodegree+re74+re75
    out <- re78 ~ treat*(age+educ+race+married+nodegree+re74+re75)
    A <- lalonde$treat
    Y <- lalonde$re78
    n <- length(Y)
    nt <- sum(A)
    stopifnot(n==614,nt==185)
    L <- colMeans((model.matrix(out,transform(lalonde,treat=1))-
                   model.matrix(out,transform(lalonde,treat=0)))[A==1,])
    run <- function(...) weightit(f,data=lalonde,estimand="ATT",method="ebal",...)
    fits <- list(default=run(),BFGS=run(solver="optim"),
                 loose=run(solver="optim",reltol=1e-8))
    X <- attr(fits$default,"Mparts")$Xtreat
    stopifnot(ncol(X)==9,all(X[,1]==1))
    print(colnames(X))

    ## [1] "(Intercept)" "age"         "educ"        "raceblack"   "racehispan"
    ## [6] "married"     "nodegree"    "re74"        "re75"

    gradient <- getFromNamespace(".gradient","WeightIt")
    src <- function(s) deparse(body(getFromNamespace(s,"WeightIt")),width.cutoff=120)
    cat(grep("H_treat|H_out_treat|crossprod\\(psi_b",src(".compute_vcov"),value=TRUE),sep="\n")

    ##             H_treat <- {
    ##             H_out_treat <- {
    ##             psi_b <- psi_b + psi_treat(btreat, Xtreat, A, SW) %*% .solve_hessian(-H_treat, t(H_out_treat), model = "weights")
    ##             H_treat <- {
    ##                 H_out_treat <- crossprod(psi_out(bout, 1, Y, Xout, SW, offset), dw_dBtreat)
    ##                 H_out_treat <- .gradient(function(Btreat) {
    ##             psi_b <- psi_b + psi_treat(btreat.list, Xtreat.list, A.list, SW) %*% .solve_hessian(-H_treat, t(H_out_treat),
    ##             B1 <- crossprod(psi_b)

    cat(grep("squish|eps.*2|jacob.*f_new",src(".gradientFD"),value=TRUE),sep="\n")

    ##     .eps <- squish(abs(.x) * .eps, lo = .eps, hi = Inf)
    ##             .x[j] <- .x0[j] + .eps[j]/2
    ##             jacob <- matrix(0, nrow = length(f_new_r), ncol = length(.parm), dimnames = list(names(f_new_r), names(.x)[.parm]))
    ##             .x[j] <- .x0[j] - .eps[j]/2
    ##         jacob[, jj] <- (f_new_r - f_new_l)/.eps[j]

    print(formals(gradient)[c(".eps",".direction",".method")])

    ## $.eps
    ## [1] 1e-08
    ##
    ## $.direction
    ## [1] "center"
    ##
    ## $.method
    ## [1] "fd"

We could fit a separate regression in each arm and get exactly the same
fitted values. I kept the nine columns from the package but used a
positive exponent so I had to change the sign of its tilt coefficient. I
use sums for all the scores below. Where did the n go? It cancels when
we write the sandwich as a sum of squared contributions to the estimate.

## Two calculations of the same covariance

To get the package covariance back I used the original outcome
regressors and took finite differences of sums of scores as in the
package. I checked the quadratic form for the contrast against the
stored covariance. Notice which matrix we transpose. We use the balance
Jacobian as is but transpose the cross derivative for the outcome.

    packageFit <- function(w) {
      obj <- lm_weightit(out,data=lalonde,weightit=w)
      M <- attr(w,"Mparts")
      stopifnot(obj$vcov_type=="asympt",identical(X,M$Xtreat),
                is.null(M$hess_treat),is.null(M$dw_dBtreat))
      Z <- model.matrix(obj)
      W <- w$weights
      SW <- rep(1,n)
      psi <- function(d) M$psi_treat(d,X,M$A,SW)
      weights <- function(d) M$wfun(d,X,M$A)
      d <- M$btreat
      score <- function(u) obj$psi(coef(obj),Z,Y,u,offset=0)
      B <- gradient(function(d) colSums(psi(d)),d)
      H <- gradient(function(d) colSums(score(weights(d))),d)
      corrected <- score(W)+psi(d)%*%solve(-B,t(H))
      proj <- solve(crossprod(Z,W*Z),L)
      rows <- drop(corrected%*%proj)
      se <- sqrt(drop(L%*%vcov(obj)%*%L))
      stopifnot(max(abs(W-weights(d)))<1e-10,abs(sqrt(sum(rows^2))-se)<1e-6)
      list(estimate=sum(L*coef(obj)),se=se,rows=rows,b=-as.numeric(d),B=B)
    }
    pkg <- lapply(fits,packageFit)

We next solve the three systems in Lean’s `blockSolve` formula. The
derivative columns are X for analytic derivatives. For a centered
difference, we use the equivalent hyperbolic sine formula to avoid
subtracting nearly equal numbers. The centered differences are exact in
real arithmetic. Direct differences of summed scores in double precision
can incur additional rounding error.

    xt <- drop(crossprod(X,A))
    G1 <- crossprod(X,A*X)
    k1 <- solve(G1,xt)
    arm1 <- solve(G1,crossprod(X,A*Y))
    control <- function(b) (1-A)*exp(drop(X%*%b))
    arm0 <- function(b) {
      U <- control(b)
      solve(crossprod(X,U*X),crossprod(X,U*Y))
    }
    project <- function(b,c1=arm1,c0=arm0(b),eps=0) {
      U <- control(b)
      r1 <- Y-drop(X%*%c1)
      r0 <- Y-drop(X%*%c0)
      gap <- drop(X%*%(c1-c0))
      est <- sum(A*gap)/nt
      k0 <- solve(crossprod(X,U*X),xt)
      D <- X
      if(eps>0) {
        h <- pmax(abs(b),1)*eps/2
        D <- sweep(sinh(sweep(X,2,h,"*")),2,h,"/")
      }
      B <- crossprod(X,U*D)
      rhs <- drop(crossprod(D,U*r0*drop(X%*%k0)))
      d <- solve(B,rhs)
      rows <- (A*r1*drop(X%*%k1)-U*r0*drop(X%*%k0)+(U-A)*drop(X%*%d))/nt
      full <- rows+A*(gap-est)/nt
      scores <- crossprod(X,cbind(U-A,-A*r1,-U*r0))/n
      list(estimate=est,se=sqrt(sum(rows^2)),full=sqrt(sum(full^2)),rows=rows,
           B=B,scores=apply(abs(scores),2,max))
    }
    compare <- function(fit) {
      fd <- project(fit$b,eps=1e-8)
      exact <- project(fit$b)
      delta <- max(abs(fit$rows-fd$rows))
      stopifnot(abs(fd$estimate-fit$estimate)<1e-6,delta<1e-4,
                abs(fd$se-fit$se)<1e-4,max(abs(fit$B-fd$B))/n<1e-6)
      c(package=fit$se,analytic=exact$se,stableFD=fd$se,full=fd$full,
        maxRowGap=delta)
    }
    print(t(vapply(pkg,compare,numeric(5))),digits=11)

    ##              package     analytic     stableFD         full        maxRowGap
    ## default 770.15453145 770.15453140 770.15453140 789.74480013 1.0651638540e-06
    ## BFGS    770.15453139 770.15453141 770.15453141 789.74480013 7.6283652461e-07
    ## loose   770.15453127 770.15453134 770.15453134 789.74480010 8.2813949120e-07

## Perturbing the three fits

We refine the default balance solution and recompute the regressions. We
perturb the coefficient on standardized 1974 earnings by s. At each new
tilt we refit the control regression, then move the treated intercept up
and the control intercept down by s squared dollars. We check the sizes
of all three equation errors and the resulting change in the adjusted
estimate. The regressions have a direct effect on the estimate. A pure
intercept change of s dollars in the treated regression changes the
contrast by s dollars.

    b <- pkg$default$b
    for(i in 1:20) {
      u <- control(b)
      g <- crossprod(X,u-A)
      if(max(abs(g))/n < 1e-14) break
      b <- b-drop(solve(crossprod(X,u*X),g))
    }
    ref <- project(b)
    stopifnot(ref$scores[1]<1e-14)
    perturb <- function(s) {
      b1 <- b
      b1[match("re74",colnames(X))] <- b1[match("re74",colnames(X))]+s
      e <- c(1,rep(0,8))
      joint <- project(b1,arm1+s^2*e,arm0(b1)-s^2*e)
      direct <- project(b,arm1+s*e)
      stopifnot(abs(direct$estimate-ref$estimate-s)<1e-7)
      c(balance=joint$scores[1],treated=joint$scores[2],control=joint$scores[3],
        error=abs(joint$estimate-ref$estimate),seError=abs(joint$se-ref$se))
    }
    step <- .04/2^(0:7)
    tab <- t(vapply(step,perturb,numeric(5)))
    ratios <- tab[nrow(tab)-1,]/tab[nrow(tab),]
    print(cbind(step,tab),digits=5)

    ##           step    balance    treated    control      error    seError
    ## [1,] 0.0400000 6.9129e-03 4.8208e-04 4.7498e-04 3.6578e-01 3.8743e-02
    ## [2,] 0.0200000 3.4424e-03 1.2052e-04 1.1962e-04 9.0573e-02 9.5847e-03
    ## [3,] 0.0100000 1.7179e-03 3.0130e-05 3.0017e-05 2.2535e-02 2.3842e-03
    ## [4,] 0.0050000 8.5812e-04 7.5326e-06 7.5183e-06 5.6201e-03 5.9460e-04
    ## [5,] 0.0025000 4.2886e-04 1.8831e-06 1.8814e-06 1.4033e-03 1.4847e-04
    ## [6,] 0.0012500 2.1438e-04 4.7079e-07 4.7056e-07 3.5062e-04 3.7096e-05
    ## [7,] 0.0006250 1.0718e-04 1.1770e-07 1.1767e-07 8.7628e-05 9.2712e-06
    ## [8,] 0.0003125 5.3585e-05 2.9424e-08 2.9421e-08 2.1904e-05 2.3174e-06

    print(ratios,digits=6)

    ## balance treated control   error seError
    ## 2.00012 4.00002 3.99948 4.00061 4.00060

    stopifnot(max(abs(ratios[1:4]-c(2,4,4,4)))<.1)

## Matrix order at an inexact fit

I purposely took a large relative step of 0.2 this time to see any
difference. I changed the 1974 earnings coefficient by 0.04 and raised
one intercept a dollar and lowered the other a dollar. I compared the
projected rows with what I got plugging all three perturbed scores into
the WeightIt formula. To check which way to solve I tried transposing
the balance matrix too. I wouldn’t use this step for estimation.

    probe <- b
    probe[match("re74",colnames(X))] <- probe[match("re74",colnames(X))]+.04
    e <- c(1,rep(0,8))
    c1 <- arm1+e
    c0 <- arm0(probe)-e
    large <- project(probe,c1,c0,.2)
    psi <- function(d) X*(A-control(-d))
    score <- function(d) X*(control(-d)*(Y-drop(X%*%c0)))
    B <- gradient(function(d) colSums(psi(d)),-probe,.eps=.2)
    H <- gradient(function(d) colSums(score(d)),-probe,.eps=.2)
    G0 <- crossprod(X,control(probe)*X)
    tr <- drop(X%*%k1)*A*(Y-drop(X%*%c1))
    projected <- function(mat) {
      adj <- score(-probe)+psi(-probe)%*%solve(-mat,t(H))
      (tr-drop(adj%*%solve(G0,xt)))/nt
    }
    gap <- max(abs(projected(B)-large$rows))
    reversed <- max(abs(projected(t(B))-large$rows))
    print(c(maxAsymmetry=max(abs(B-t(B))),stored=gap,transposed=reversed))

    ## maxAsymmetry       stored   transposed
    ## 1.697501e+00 5.684342e-14 4.098609e-03

    stopifnot(max(abs(B-large$B))<1e-8,gap<1e-7,reversed>1e-5)

## Correct odds with a nonlinear control mean

Here is a case we can do by hand. Take six people with the same
probability each. At each of 0, 1 and 2 for the covariate take one
treated person and one control. Give the treated zero and the controls
1, −2 and 1 respectively. We have odds of one and balance both the
constant and the covariate with a tilt of zero. We fit zero in both
regressions even though we made the control mean nonlinear.

I get 4 for the analytic variance with fixed rows. With finite
differences the second column of the difference matrix has entries
sinh(h x)/h. I used 256 bits to solve the two equations for balance.
Square the three fitted corrections, add up and multiply by four thirds
for the extra variance. We get no cross term since the control residuals
add to zero and are orthogonal to x.

    library(Rmpfr)
    extra <- function(eps) {
      h <- mpfr(eps,256)/2
      d0 <- sinh(h)/h
      d1 <- sinh(2*h)/h
      d2 <- sinh(h)/h
      B11 <- 3*d0
      B12 <- d2+d1
      B21 <- 3*d0
      B22 <- d2+2*d1
      rhs <- d1-2*d2
      det <- B11*B22-B12*B21
      k <- c(-B12*rhs/det,B11*rhs/det)
      shift <- k[1]+(0:2)*k[2]
      v <- (2*sum(shift^2)+2*sum((c(1,-2,1)+shift)^2))/3
      stopifnot(det>0,v>4,abs(v-4-4*sum(shift^2)/3)<mpfr("1e-68",256))
      as.numeric(v-4)
    }
    print(vapply(c("0.2","0.02","1e-8"),extra,numeric(1)),digits=8)

    ##           0.2          0.02          1e-8
    ## 6.6115613e-05 6.6661112e-09 4.1666667e-34

I get a very small positive difference with the default step even if I
could do the arithmetic exactly. I constructed this example to see what
keeping the step fixed would do. It tells us little about rounding in
WeightIt or how often the LaLonde interval would cover.