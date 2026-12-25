Suppose we have three profiles. Can we get the same bounds fitting just
an intercept and a slope? Also what do we miss in differentiating the
endpoints if we forget we have to fit the propensity again? We set the
odds bound at 1.5 throughout.

## Three profiles

Give X the values −1, 0 and 1 with probability one third each. Multiply
X by log 2 for the log odds of treatment. To twice X add the treatment
dummy and an independent error of −1, 0 or 1 with probabilities one
quarter, one half and one quarter respectively to get the outcome.
Notice the 0.6 quantile of the error. We get zero even if we change the
sign. So we really only need the intercept and slope in both
regressions.

    L <- 1.5
    tau <- L/(1+L)
    d <- expand.grid(error=-1:1, a=0:1, x=-1:1)
    X <- cbind(1,d$x)
    a <- d$a
    y <- 2*d$x + a + d$error
    e <- plogis(log(2)*d$x)
    p <- ifelse(a==1,e,1-e)*ifelse(d$error==0,.5,.25)/3
    stopifnot(abs(sum(p)-1)<1e-12,qr(X)$rank==2)

We used a quasibinomial logit on the weighted rows since we have
fractional frequencies. We get the same score as with the binomial. To
check the derivative we tightened the convergence tolerance to 1e-13. We
fitted the weighted linear quantile regression in the book for each sign
and arm. We calculated the numerator from the residuals and tried the
minimized loss formula separately. We calculated the denominator again
each time. First we differentiated keeping the propensity fixed. Then we
added what we got from differentiating the logit score. In each row this
score is just the treatment residual times the regressors. We could
solve the information equations for all the rows together.

    evaluate <- function(X,a,y,p,G=X,check=FALSE,derivative=TRUE) {
      p <- p/sum(p)
      model <- glm.fit(X,a,weights=p*length(p),family=quasibinomial(),
                       control=glm.control(epsilon=1e-13,maxit=80))
      stopifnot(model$converged,model$rank==ncol(X))
      e <- model$fitted.values
      if(derivative) {
        info <- crossprod(X,X*(p*e*(1-e)))
        db <- solve(info,t(X*(a-e)))
      }
      arm <- function(k,s) {
        j <- which(a==k & p>0)
        v <- s*y[j]
        u <- if(k==1) e[j] else 1-e[j]
        odds <- (1-u)/u
        H <- G[j,,drop=FALSE]
        w <- p[j]*odds
        b <- suppressWarnings(quantreg::rq.wfit(H,v,tau=tau,weights=w,
                                               method="br"))$coefficients
        q <- drop(H %*% b)
        r <- v-q
        den <- sum(p[j]/u)
        raw <- sum(p[j]*(r*(1+L^sign(r)*odds)+q/u))/den
        penalty <- (L-1/L)*(pmax(0,-r)+tau*r)
        value <- sum(p[j]*(v/u+odds*penalty))/den
        stopifnot(abs(raw-value)<1e-9)
        if(!derivative) return(value)
        fixed <- numeric(length(p))
        fixed[j] <- ((v-value)/u + odds*penalty)/den
        grad <- -(2*k-1)*crossprod(X[j,,drop=FALSE],w*(v+penalty-value))/den
        full <- fixed + drop(t(grad)%*%db)
        margin <- balance <- NA_real_
        if(check) {
          tie <- abs(r)<1e-8
          T <- H[tie,,drop=FALSE]
          stopifnot(qr(T)$rank==ncol(H))
          slope <- ifelse(tie,.1,as.numeric(r<0)-tau)
          dual <- w*slope
          # Cancel the column residual using only tied rows.
          err <- crossprod(H,dual)
          adjust <- if(nrow(T)==ncol(T)) solve(t(T),err) else
                      T%*%solve(crossprod(T),err)
          dual[tie] <- dual[tie]-drop(adjust)
          g <- dual[tie]/w[tie]
          margin <- min(g+tau,1-tau-g)
          balance <- max(abs(crossprod(H,dual)))
          stopifnot(margin>0,balance<1e-9)
        }
        list(v=value,fixed=fixed,full=full,den=den,margin=margin,balance=balance)
      }
      arms <- list(arm(1,-1),arm(0,1),arm(1,1),arm(0,-1))
      pair <- function(v) c(-v[[1]]-v[[2]],v[[3]]+v[[4]])
      if(!derivative) return(pair(arms))
      combine <- function(key) {
        g <- lapply(arms,"[[",key)
        rbind(lower=-g[[1]]-g[[2]],upper=g[[3]]+g[[4]])
      }
      list(value=pair(lapply(arms,"[[","v")),fixed=combine("fixed"),full=combine("full"),
           diagnostics=do.call(rbind,lapply(arms,function(b) unlist(b[c("den","margin","balance")]))))
    }
    sat <- model.matrix(~factor(d$x)-1)
    pop <- evaluate(X,a,y,p,check=TRUE)
    profile <- evaluate(sat,a,y,p,G=sat,derivative=FALSE)
    omit <- evaluate(X,a,y,p,G=X[,1,drop=FALSE],derivative=FALSE)
    tab <- rbind(profile=profile, shared=pop$value, no_slope=omit)
    colnames(tab) <- c('lower','upper')
    print(tab)

    ##              lower    upper
    ## profile  0.7916667 1.208333
    ## shared   0.7916667 1.208333
    ## no_slope 0.4444444 1.587963

    print(pop$diagnostics)

    ##      den margin      balance
    ## [1,]   1    0.3 3.469447e-18
    ## [2,]   1    0.3 0.000000e+00
    ## [3,]   1    0.3 3.469447e-18
    ## [4,]   1    0.3 6.938894e-18

    stopifnot(max(abs(pop$value-profile))<1e-10,
              omit[1]<profile[1],omit[2]>profile[2])

We made up a study of 1,800 people with exactly as many in each cell as
we would expect in the population. We drew 1,800 people independently
with replacement 1,000 times. In each resample we compared the endpoints
after refitting with what we got from the first order expansion on that
very same refit.

    set.seed(51822)
    n <- 1800
    r <- rmultinom(1000,n,p)/n
    refits <- do.call(cbind,parallel::mclapply(seq_len(ncol(r)),function(i)
      evaluate(X,a,y,r[,i],derivative=FALSE),mc.cores=6))
    stopifnot(identical(dim(refits),c(2L,1000L)),all(is.finite(refits)))
    delta <- sqrt(n)*(refits-pop$value)
    change <- sqrt(n)*(r-p)
    rmse <- function(D) sqrt(rowMeans((delta-D%*%change)^2))
    print(data.frame(sd=apply(delta,1,sd),fixed_error=rmse(pop$fixed),
                     refit_error=rmse(pop$full)))

    ##             sd fixed_error refit_error
    ## lower 1.512844    3.568294  0.07675632
    ## upper 1.535169    3.449019  0.07564602

We got the same bounds fitting one regression across profiles as we did
taking them separately. But when we left out the slope in the quantile
regression we got a wider interval at both ends. For the linear
approximation we got quite a change just by allowing for the propensity
fit. Multiplying by the square root of sample size we got a drop in root
mean squared error from 3.57 to 0.077 for the lower endpoint and from
3.45 to 0.076 for the upper.

## Derivative check

We tried changing the frequencies in twelve fixed ways keeping their sum
the same. We went a little each way to get centered differences and
checked against the derivatives. Each time we fitted the logit and all
four quantile regressions again. For NHEFS we used the covariates in the
chapter and the observed frequencies. Of course we can’t check rank or
the quantile conditions in the population this way.

    directions <- function(X,a,y,p,fit,step) {
      set.seed(51823)
      v <- matrix(rnorm(12*length(p)),length(p))
      v <- sweep(v,2,drop(crossprod(p,v)))*p
      fd <- vapply(seq_len(ncol(v)),function(i) {
        at <- function(sign) evaluate(X,a,y,p+sign*step*v[,i],derivative=FALSE)
        (at(1)-at(-1))/(2*step)
      },numeric(2))
      c(full=max(abs(fd-fit$full%*%v)),fixed=max(abs(fd-fit$fixed%*%v)))
    }
    d2 <- causaldata::nhefs_complete
    X2 <- model.matrix(~sex + age + race + education + smokeintensity +
                         smokeyrs + exercise + active + wt71,d2)
    a2 <- d2$qsmk
    y2 <- d2$wt82_71
    p2 <- rep(1/nrow(X2),nrow(X2))
    observed <- evaluate(X2,a2,y2,p2,check=TRUE)
    rownames(observed$diagnostics) <- c('treated negative','control positive','treated positive','control negative')
    print(observed$value)

    ## [1] 1.035369 5.725173

    print(observed$diagnostics,digits=5)

    ##                      den   margin    balance
    ## treated negative 0.99560 0.011974 3.0531e-16
    ## control positive 0.99976 0.016740 1.1276e-16
    ## treated positive 0.99560 0.011253 1.2768e-15
    ## control negative 0.99976 0.018803 1.7174e-16

    diffs <- rbind(population=directions(X,a,y,p,pop,1e-5),
                   NHEFS=directions(X2,a2,y2,p2,observed,1e-6),
                   NHEFS_half=directions(X2,a2,y2,p2,observed,5e-7))
    print(diffs,digits=6)

    ##                   full   fixed
    ## population 6.07854e-11 1.93294
    ## NHEFS      1.65543e-09 0.33234
    ## NHEFS_half 2.95278e-09 0.33234

    stopifnot(max(diffs[,"full"])<1e-6)

Look how close the inverse weight denominators per observation are to
one in NHEFS. We got 0.99560 and 0.99976. We still have to differentiate
both. Trying twelve directions and two step sizes we get a maximum
absolute difference below 3e-9 if we allow for refitting the propensity
and 0.33234 if we keep the fitted probabilities fixed in the derivative.
We only varied the observed frequencies a little here.