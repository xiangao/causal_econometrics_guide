How close to zero do we get in the mean estimating equations in the Lean
proofs for AIPW and IPWRA? We used all 4,642 births and the same 999
resamples as in the book. We also tried the derivative calculation
leaving small errors in all three sets of equations.

## Regression equations

We ran the logit on marital status, age, first birth and education. For
the outcome we dropped education and added prenatal care. We included a
constant in both models. For smokers and nonsmokers separately we ran
least squares for AIPW and weighted by the reciprocal of the arm
probability for IPWRA.

For the logit we took fitted minus observed smoking status, multiplied
by the regressors and averaged. For each outcome regression we used the
regressors times the weighted prediction error. We put in zero for
somebody in the other arm and averaged over everybody. Then we took the
biggest number in absolute value over all the equations and compared
with 1/n. Of course it matters what units we use for both the regressors
and the outcome.

    d <- haven::read_dta("~/projects/books/causal_econometrics_guide/cattaneo2.dta")
    X <- model.matrix(~prenatal1+mmarried+mage+fbaby,d)
    Z <- model.matrix(~mmarried+mage+fbaby+medu,d)
    a <- as.numeric(d$mbsmoke)
    y <- as.numeric(d$bweight)
    n <- length(a)
    stopifnot(n==4642,sum(a)==864)
    both <- function(i,epsilon=1e-8) {
      z <- Z[i,]
      x <- X[i,]
      A <- a[i]
      Y <- y[i]
      ps <- glm.fit(z,A,family=binomial(),control=glm.control(epsilon=epsilon,maxit=100))
      p <- ps$fitted.values
      stopifnot(ps$converged,all(p>0 & p<1))
      logit <- max(abs(crossprod(z,p-A)/n))
      fit <- function(weighted) {
        arm <- function(k) {
          id <- A==k
          e <- if (k==1) p else 1-p
          m <- if (weighted) lm.wfit(x[id,],Y[id],1/e[id]) else lm.fit(x[id,],Y[id])
          pred <- drop(x%*%m$coefficients)
          err <- pred-Y
          w <- if (weighted) id/e else id
          normal <- max(abs(crossprod(x,w*err)/n))
          value <- if (weighted) mean(pred) else mean(pred-id/e*err)
          list(value=value,normal=normal)
        }
        tr <- arm(1)
        co <- arm(0)
        c(value=tr$value-co$value,normal=max(tr$normal,co$normal))
      }
      c(logit=logit,AIPW=fit(FALSE),IPWRA=fit(TRUE))
    }
    set.seed(6402)
    rows <- replicate(999,sample.int(n,replace=TRUE),simplify=FALSE)
    fits <- parallel::mclapply(c(list(seq_len(n)),rows),function(i)
      rbind(default=both(i),tight=both(i,1e-13)),mc.cores=6)
    stopifnot(all(vapply(fits,is.matrix,logical(1))))
    default <- do.call(rbind,lapply(fits,function(v) v[1,]))
    tight <- do.call(rbind,lapply(fits,function(v) v[2,]))
    stopifnot(all(is.finite(default)),all(is.finite(tight)))
    print(default[1,])

    ##         logit    AIPW.value   AIPW.normal   IPWRA.value  IPWRA.normal
    ##  1.241748e-08 -2.337737e+02  1.636887e-10 -2.331792e+02  6.357450e-11

    print(1/n)

    ## [1] 0.0002154244

    print(apply(default[-1,c(1,3,5)],2,max))

    ##        logit  AIPW.normal IPWRA.normal
    ## 8.690429e-08 3.059075e-09 6.076945e-10

    score <- function(fit) cbind(AIPW=pmax(fit[,1],fit[,3]),IPWRA=pmax(fit[,1],fit[,5]))
    print(colSums(score(default)<=1/n))

    ##  AIPW IPWRA
    ##  1000  1000

    print(apply(abs(default[,c(2,4)]-tight[,c(2,4)]),2,max))

    ##   AIPW.value  IPWRA.value
    ## 1.499323e-06 7.505932e-07

    print(apply(default[-1,c(2,4)],2,sd))

    ##  AIPW.value IPWRA.value
    ##    23.98729    24.24844

    stopifnot(all(score(default)<=1/n),all(score(tight)<=1/n),
              max(abs(default[1,c(2,4)]-c(-233.7737,-233.179)))<0.001)

## Differentiating at nonzero residuals

Suppose we missed by 1/(2n) in all five coordinates, in opposite
directions for the logit and the arms. We solved these shifted equations
and differentiated the contrast there. What else changes when we vary
the logit coefficients? With IPWRA we have to vary the weights in the
outcome equations too. With AIPW we have to vary the augmentation. When
we put more weight on one birth we take it off the others
proportionately. So we subtract the mean of the slopes using the
frequencies as weights. We checked our answers for the two arms by
solving all 15 equations for the coefficient changes at once.

    offset <- rep(c(-1,1),length.out=5)/(2*n)
    start <- glm.fit(Z,a,family=binomial())$coefficients
    shifted <- function(q,weighted,delta) {
      b <- start
      for (j in 1:8) {
        p <- plogis(drop(Z%*%b))
        H <- crossprod(Z,(q*p*(1-p))*Z)
        score <- drop(crossprod(Z,q*(p-a)))-delta
        if (max(abs(score))<1e-13) break
        b <- b-drop(solve(H,score))
      }
      stopifnot(max(abs(score))<1e-13)
      arm <- function(k) {
        D <- as.numeric(a==k)
        e <- if (k==1) p else 1-p
        w <- if (weighted) D/e else D
        r <- if (k==1) delta else -delta
        G <- crossprod(X,(q*w)*X)
        coef <- solve(G,crossprod(X,q*w*y)+r)
        pred <- drop(X%*%coef)
        u <- w*(y-pred)
        stopifnot(max(abs(crossprod(X,-q*u)-r))<1e-8)
        row <- if (weighted) pred else pred+u/e
        imbalance <- if (weighted) rep(1,n) else 1-D/e
        change <- u*drop(X%*%solve(G,crossprod(X,q*imbalance)))
        g <- crossprod(Z,q*(1-e)*(if (weighted) change else u/e))
        cross <- if (weighted) crossprod(X,(q*(2*k-1)*(1-e)*u)*Z) else matrix(0,5,5)
        list(value=sum(q*row),slope=row+change,g=g,row=row,G=G,cross=cross,
             normal=(-u)*X,gradient=crossprod(X,q*imbalance))
      }
      tr <- arm(1)
      co <- arm(0)
      slope <- tr$slope-co$slope-(a-p)*drop(Z%*%solve(H,tr$g+co$g))
      psi <- slope-sum(q*slope)
      zero <- matrix(0,5,5)
      J <- rbind(cbind(H,zero,zero),cbind(tr$cross,tr$G,zero),cbind(co$cross,zero,co$G))
      equations <- cbind((p-a)*Z,tr$normal,co$normal)
      centered <- sweep(equations,2,drop(crossprod(equations,q)))
      changes <- -solve(J,t(centered))
      db <- if (weighted) numeric(5) else -tr$g-co$g
      gradient <- c(db,tr$gradient,-co$gradient)
      row <- tr$row-co$row
      joint <- row-sum(q*row)+drop(gradient%*%changes)
      stopifnot(max(abs(joint-psi))<1e-6)
      list(value=tr$value-co$value,psi=psi,joint=max(abs(joint-psi)))
    }
    check <- function(weighted) {
      q <- rep(1/n,n)
      fit <- shifted(q,weighted,offset)
      zero <- shifted(q,weighted,0*offset)
      index <- unique(c(round(seq(1,n,length.out=20)),which.max(abs(fit$psi))))
      h <- 1e-7
      errors <- vapply(index,function(i) {
        v <- as.numeric(seq_len(n)==i)-q
        plus <- shifted(q+h*v,weighted,offset)$value
        minus <- shifted(q-h*v,weighted,offset)$value
        (plus-minus)/(2*h)-fit$psi[i]
      },numeric(1))
      stopifnot(max(abs(errors))<0.001,abs(mean(fit$psi))<1e-9)
      c(records=length(index),estimate=fit$value,shift=fit$value-zero$value,
        se=sd(fit$psi)/sqrt(n),zero_se=sd(zero$psi)/sqrt(n),joint=fit$joint,error=max(abs(errors)))
    }
    print(rbind(AIPW=check(FALSE),IPWRA=check(TRUE)),digits=8)

    ##       records   estimate        shift        se   zero_se         joint
    ## AIPW       21 -233.84446 -0.070718080 24.541931 24.562861 3.6379788e-12
    ## IPWRA      21 -233.22978 -0.050630768 24.878598 24.889595 1.4479156e-09
    ##               error
    ## AIPW  7.3505196e-06
    ## IPWRA 7.5593751e-05

Even if we pass all the checks on the births and the resamples, how
would we know how fast the errors go to zero with the R stopping rules?
In Lean we take the coefficients if they pass and have a separate way of
getting them if they don’t.