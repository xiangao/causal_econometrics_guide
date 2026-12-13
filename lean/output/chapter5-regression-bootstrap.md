We check when a regression with fewer coefficients than profiles
recovers the profile bounds. We also check how refitting the propensity
changes the derivative of each endpoint. We use the odds bound 1.5
throughout.

## Three profiles

Each value of X in {−1, 0, 1} has probability one third. The log odds of
treatment are X times log 2. The outcome is 2X plus the treatment
indicator plus an independent error. The error takes values −1, 0 and 1
with probabilities one quarter, one half and one quarter. At quantile
level 0.6 the error quantile is zero for either outcome sign. The
intercept and slope therefore represent both regressions exactly.

    L <- 1.5
    tau <- L/(1+L)
    d <- expand.grid(error=-1:1, a=0:1, x=-1:1)
    X <- cbind(1,d$x)
    a <- d$a
    y <- 2*d$x + a + d$error
    e <- plogis(log(2)*d$x)
    p <- ifelse(a==1,e,1-e)*ifelse(d$error==0,.5,.25)/3
    stopifnot(abs(sum(p)-1)<1e-12,qr(X)$rank==2)

We fit the logit to the weighted rows. We use the quasibinomial family
for fractional frequencies. It uses the same logistic score as the
binomial fit. We set the convergence tolerance to 1e-13 for the
derivative check. For each signed arm we fit the chapter’s weighted
linear quantile regression. We compute the residual numerator and
separately evaluate the minimized loss formula. The arm denominator is
recomputed at every fit. We return the derivative with the propensity
held fixed and the additional term from differentiating the logistic
score. A row of the latter score is the covariate vector times the
treatment residual. We solve the information equations in all row
directions together.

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

We fix a study of 1,800 participants whose counts equal their population
expectations. Each of the 1,000 resamples draws 1,800 participants
independently with replacement. We compare the refitted endpoints with
their first-order expansions. This is a comparison of estimators on the
same refits.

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

The shared regressions and the separate profile fits recover the same
bounds. Removing the slope from the quantile regression widens the
interval on both sides. Including the propensity response in the linear
approximation reduces the root mean squared error from 3.57 to 0.077 for
the lower endpoint and from 3.45 to 0.076 for the upper endpoint. The
errors are on the square-root sample-size scale.

## Derivative check

We perturb the row frequencies in twelve fixed directions that preserve
total mass. We compare the derivatives with centered differences that
refit the propensity and all four quantile regressions at each
perturbation. For NHEFS we use the chapter’s covariate list and observed
row frequencies. The sample checks cannot establish population rank or
quantile conditions.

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

In the NHEFS fit, the two inverse-weight denominators divided by sample
size are 0.99560 and 0.99976. Both enter the derivative. Across twelve
directions and two step sizes, the largest absolute discrepancy is below
3e-9 with propensity refitting and 0.33234 when the derivative holds the
fitted probabilities fixed. These checks concern local changes to the
observed row frequencies.
