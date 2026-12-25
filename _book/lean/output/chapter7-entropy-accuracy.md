We check the `ebal` and `lm-weightit` calculations in `matching.qmd` and
the separately normalized weighted means in the five-route comparison.
The 614 LaLonde records are fixed. We vary the balance solver and
perturb one fitted coefficient. The outcome is earnings in 1978. We use
the same features in the exponential weights and in both arm
regressions.

## What the software checks

What exactly did we ask WeightIt to do when we asked for exact balance
with a binary treatment? It depends on whether we have rootSolve
installed. With multiroot the package takes a root if the reported
precision is below 0.00001. With a nonzero starting value accepted this
way it calls BFGS for zero iterations. Going straight to BFGS we have a
tolerance on the objective. After convergence we get a warning if any
gradient component exceeds 0.0001 in absolute value. Let’s look at the
weights and gradient we actually got.

    library(MatchIt)
    library(WeightIt)
    stopifnot(requireNamespace("rootSolve",quietly=TRUE))
    print(sapply(c("MatchIt","WeightIt","rootSolve"),function(x) as.character(packageVersion(x))))

    ##   MatchIt  WeightIt rootSolve
    ##   "4.7.2"   "2.0.0" "1.8.2.4"

    impl <- deparse(body(getFromNamespace("weightit2ebal","WeightIt")),width.cutoff=140)
    cat(grep("reltol|rootSolve|estim.precis|1e-0[45]|all\\(coef_start",impl,value=TRUE),sep="\n")

    ##     reltol <- ...get("reltol", 1e-10)
    ##     arg::arg_number(reltol)
    ##             else if (rlang::is_installed("rootSolve"))
    ##             rlang::check_installed("rootSolve")
    ##             opt.out <- .FISTA_ebal(coef_start, S = s.weights_t, C = C, Q = Q, N = N, M = M, tols = tols, reltol = reltol, maxit = maxit)
    ##                   rootSolve::multiroot(f = gradient.EB, start = coef_start, S = s.weights_t, C = C, Q = Q, rtol = reltol, atol = reltol, ctol = reltol)
    ##             if (!null_or_error(out) && utils::hasName(out, "root") && utils::hasName(out, "estim.precis") && is_number(out[["estim.precis"]]) &&
    ##                 out[["estim.precis"]] < 1e-05) {
    ##             opt.out <- optim(par = coef_start, fn = objective.EB, method = "BFGS", control = list(trace = 1, reltol = reltol, maxit = if (all(coef_start ==
    ##             opt.out <- optim(par = coef_start, fn = objective.EB, gr = gradient.EB, method = "BFGS", control = list(trace = 1, reltol = reltol,
    ##         else if (any(abs(opt.out$gradient) > tols + 1e-04)) {

    f <- treat ~ age + educ + race + married + nodegree + re74 + re75
    A <- lalonde$treat
    Y <- lalonde$re78
    n <- length(Y)
    nt <- sum(A)
    X <- cbind(intercept=1,scale(model.matrix(f,lalonde)[,-1]))
    stopifnot(n==614,nt==185,ncol(X)==9)
    run <- function(...) weightit(f,data=lalonde,estimand="ATT",method="ebal",
                                  include.obj=TRUE,...)
    default <- run()
    stopifnot(all(default$obj[[1]]$opt.out$counts==0),
              identical(default$weights,run(solver="multiroot")$weights))

To compare with the proof we have to change the units. The package
transforms the columns and divides by the number treated. We divide by
everybody. We left the constant alone and standardized the other columns
once. Write X = ZM for going from the package design Z to our X. We
computed the gradient again, multiplied by the transpose of M and then
by minus the fraction treated to get the residual in the proof. We can
bound the largest absolute entry using the largest absolute column sum
of M. We only count evaluations in the final BFGS call.

    inspect <- function(w) {
      opt <- w$obj[[1]]$opt.out
      Z <- attr(w,"Mparts")$Xtreat
      U <- (1-A)*w$weights
      grad <- drop(crossprod(Z,A-U))/nt
      M <- qr.solve(Z,X)
      residual <- drop(crossprod(X,U-A))/n
      converted <- -nt/n*drop(crossprod(M,grad))
      bound <- nt/n*max(colSums(abs(M)))*max(abs(grad))
      stopifnot(max(abs(converted-residual))<1e-12,
                max(abs(residual))<=bound+1e-14,
                max(abs(Z%*%M-X))<1e-10,opt$convergence==0,qr(Z)$rank==ncol(X),
                max(abs(qr.resid(qr(Z),X)))<1e-10,
                max(abs(grad-opt$gradient))<1e-12,
                max(abs(U-(1-A)*exp(-drop(Z%*%opt$par))))<1e-9)
      c(gradient=max(abs(grad)),score=max(abs(residual)),bound=bound,
        evaluations=unname(opt$counts[1]))
    }
    fits <- list(default=default,looseRoot=run(reltol=1e-4),
                 BFGS=run(solver="optim"),looseBFGS=run(solver="optim",reltol=1e-8))
    diagnostics <- t(vapply(fits,inspect,numeric(4)))
    print(diagnostics,digits=6)

    ##              gradient       score       bound evaluations
    ## default   8.57467e-13 2.58357e-13 1.29790e-12           0
    ## looseRoot 4.58034e-07 1.38007e-07 6.93301e-07           0
    ## BFGS      2.17089e-06 1.72972e-06 3.28596e-06          48
    ## looseBFGS 1.41619e-05 1.32867e-05 2.14361e-05          40

    print(c(threshold=1/sqrt(n)))

    ##  threshold
    ## 0.04035672

    stopifnot(all(diagnostics[,"bound"]<=1/sqrt(n)))

## Estimate and variance

To see how far off we were we took Newton steps starting where the
default stopped. We ran both regressions again at each tilt. For the
adjusted estimate we averaged the fitted difference over the treated.
For Hájek we normalized the two arms separately. What should we get if
we subtract Hájek from the adjusted estimate? Multiply the difference in
weighted control and treated means for each regressor by its control
coefficient and add up. We checked this and give both HC0 standard
errors in dollars.

    b <- lm.fit(X[A==0,],log(default$weights[A==0]))$coefficients
    tilt <- function(b) (1-A)*exp(drop(X%*%b))
    for (i in 1:20) {
      U <- tilt(b)
      R <- crossprod(X,U-A)/n
      if(max(abs(R))<1e-14) break
      b <- b-drop(solve(crossprod(X,U*X)/n,R))
    }
    stopifnot(max(abs(crossprod(X,tilt(b)-A)))/n<1e-14)
    m1 <- drop(X%*%lm.wfit(X,Y,A)$coefficients)
    calc <- function(U) {
      beta <- lm.wfit(X,Y,U)$coefficients
      m0 <- drop(X%*%beta)
      g <- m1-m0
      adj <- weighted.mean(g,A)
      haj <- weighted.mean(Y,A)-weighted.mean(Y,U)
      meanGap <- drop(crossprod(X,U/sum(U)-A/nt))
      fixed <- (A*(Y-m1)-U*(Y-m0))/nt
      mix <- A*(g-adj)/nt
      stopifnot(abs(adj-haj-sum(meanGap*beta))<1e-7,
                max(abs(crossprod(X,U*(Y-m0))))/n<1e-7)
      c(adjusted=adj,hajek=haj,fixedSE=sqrt(sum(fixed^2)),
        fullSE=sqrt(sum(fixed^2)+sum(mix^2)))
    }
    ref <- calc(tilt(b))
    stopifnot(abs(ref[1]-ref[2])<1e-7)
    print(ref,digits=11)

    ##      adjusted         hajek       fixedSE        fullSE
    ## 1273.26181391 1273.26181391  770.15453140  789.74480013

    diffs <- t(vapply(fits,function(w) calc((1-A)*w$weights)-ref,numeric(4)))
    print(diffs,digits=5)

    ##              adjusted       hajek     fixedSE      fullSE
    ## default    0.0000e+00 -1.2124e-09  1.5802e-11  1.0687e-11
    ## looseRoot  1.2392e-10 -7.7623e-04  3.2501e-05  2.9246e-05
    ## BFGS       2.8558e-10 -5.6250e-03 -1.3004e-03 -1.1497e-03
    ## looseBFGS -4.6798e-07  3.1403e-02 -6.0036e-04 -1.3825e-03

    stopifnot(max(abs(diffs["default",]))<1e-6)

Would we have to get exactly the same standard error as WeightIt for the
coverage argument to work? Only approximate agreement is needed away
from balance. We put the tilt we got in the residual and composition
formulas in the proof. For each fit we compared what we got holding the
averaging rows fixed with what WeightIt got stacking the equations.

    out <- re78 ~ treat * (age + educ + race + married + nodegree + re74 + re75)
    D <- model.matrix(out,transform(lalonde,treat=1))-
         model.matrix(out,transform(lalonde,treat=0))
    L <- colMeans(D[A==1,])
    checkSE <- function(w) {
      fit <- lm_weightit(out,weightit=w,data=lalonde)
      plugin <- calc((1-A)*w$weights)
      estimate <- sum(L*coef(fit))
      software <- sqrt(drop(L%*%vcov(fit)%*%L))
      stopifnot(fit$vcov_type=="asympt",abs(estimate-plugin[1])<1e-6)
      c(software=software,plugin=unname(plugin[3]),gap=unname(software-plugin[3]))
    }
    se <- t(vapply(fits,checkSE,numeric(3)))
    print(se,digits=9)

    ##             software     plugin             gap
    ## default   770.154531 770.154531  4.64974619e-08
    ## looseRoot 770.154531 770.154564 -3.24070808e-05
    ## BFGS      770.154531 770.153231  1.30034735e-03
    ## looseBFGS 770.154531 770.153931  6.00218771e-04

    stopifnot(abs(se["default","gap"])<.001)

## Controlled perturbations

Try raising the coefficient on standardized 1974 earnings a little from
the refined solution. Now halve the increase. By what factor did the
absolute change from the reference fall? About four would suggest a
quadratic and about two a linear change. We halved eight times.

    perturb <- function(step) {
      d <- b
      d["re74"] <- d["re74"]+step
      U <- tilt(d)
      err <- abs(calc(U)-ref)
      c(score=max(abs(crossprod(X,U-A)))/n,err[1:2])
    }
    step <- .04/2^(0:8)
    changes <- t(vapply(step,perturb,numeric(3)))
    ratio <- function(x) c(NA,head(x,-1)/tail(x,-1))
    results <- cbind(step,changes,adjRatio=ratio(changes[,"adjusted"]),
                     hajRatio=ratio(changes[,"hajek"]))
    print(results,digits=5)

    ##             step      score   adjusted    hajek adjRatio hajRatio
    ##  [1,] 0.04000000 6.9129e-03 3.6258e-01 42.20415       NA       NA
    ##  [2,] 0.02000000 3.4424e-03 8.9773e-02 20.68728   4.0388   2.0401
    ##  [3,] 0.01000000 1.7179e-03 2.2335e-02 10.24203   4.0195   2.0198
    ##  [4,] 0.00500000 8.5812e-04 5.5701e-03  5.09587   4.0098   2.0099
    ##  [5,] 0.00250000 4.2886e-04 1.3908e-03  2.54168   4.0049   2.0049
    ##  [6,] 0.00125000 2.1438e-04 3.4749e-04  1.26928   4.0024   2.0025
    ##  [7,] 0.00062500 1.0718e-04 8.6847e-05  0.63425   4.0012   2.0012
    ##  [8,] 0.00031250 5.3585e-05 2.1708e-05  0.31703   4.0006   2.0006
    ##  [9,] 0.00015625 2.6792e-05 5.4267e-06  0.15849   4.0003   2.0003

    stopifnot(abs(tail(results[,"adjRatio"],1)-4)<.1,
              abs(tail(results[,"hajRatio"],1)-2)<.1)

We tried just one direction on these data. Locally we have the bound in
Lean in every direction. How fast do we get there as the sample grows?
We can’t tell for the default solver from this calculation or from the
fixed warning threshold.