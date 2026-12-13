# Use the book's random draws for the binary example and for a matched
# continuous-treatment experiment. Each run uses a fresh R process.
cf_book <- function(book="~/projects/books/causal_econometrics_guide") {
    library(fixest)
    library(parallel)
    q <- readLines(file.path(path.expand(book),"poisson-iv.qmd"),warn=FALSE)
    start <- which(q=="```{r demo-r}")
    stopifnot(length(start)==1L)
    end <- min(which(seq_along(q)>start & q=="```"))
    e <- new.env(parent=globalenv())
    invisible(capture.output(eval(parse(text=q[(start+1):(end-1)]),envir=e)))
    stopifnot(identical(dim(e$boot),c(499L,2L)),all(is.finite(e$boot)),
              identical(names(e$df),c("y1","y2","z","x","id","time","mean_z","mean_x")))
    e
}

cf_panel <- function(e,unbalanced=FALSE) {
    d <- e$df
    d$D <- .8*d$z+.5*d$x+e$c_i+e$v2
    set.seed(173)
    d$Y <- rpois(nrow(d),exp(.5+.8*d$D+.4*d$x+e$a_i+.2*e$v2))
    if (unbalanced) d <- d[!(d$id%%2==0 & d$time==5),]
    d$mz <- ave(d$z,d$id)
    d$mx <- ave(d$x,d$id)
    fe <- feols(D~z+x|id,d)
    mu <- feols(D~z+x+mz+mx,d)
    bad <- feols(D~z+x+mx,d)
    d$v <- resid(fe)
    d$w <- resid(mu)
    d$omit <- resid(bad)
    d$fitted <- fitted(fe)
    d$delta <- d$w-d$v
    lm1 <- feols(Y~fitted+x|id,d)
    lm2 <- feols(Y~D+v+x|id,d)
    lm3 <- feols(Y~x|id|D~z,d)
    err <- c(slope=max(abs(coef(fe)-coef(mu)[c("z","x")])),
             shift=max(abs(d$delta-ave(d$delta,d$id))),
             linear=max(abs(coef(lm3)[1]-c(coef(lm1)[1],coef(lm2)[1]))))
    pp <- function(col) {
        a <- d
        a$r <- d[[col]]
        fit <- fepois(Y~D+r+x|id+time,a,notes=FALSE,glm.tol=1e-11,fixef.tol=1e-9)
        stopifnot(isTRUE(fit$convStatus))
        fit
    }
    v <- pp("v")
    w <- pp("w")
    miss <- pp("omit")
    err <- c(err,ppml=max(abs(coef(v)-coef(w))),fitted=max(abs(fitted(v)-fitted(w))))
    err <- c(err,sum=abs(sum(coef(v)[1:2])-sum(coef(miss)[1:2])),
             product=unname(abs(coef(v)[2]*coef(fe)["z"]-coef(miss)[2]*coef(bad)["z"])),
             omit_fit=max(abs(fitted(v)-fitted(miss))))
    stopifnot(max(err[1:3])<1e-9,max(err[4:8])<1e-5,nobs(v)==nobs(w))
    list(rows=nrow(d),kept=nobs(v),errors=err,
         omit_shift=max(abs(d$omit-d$v-ave(d$omit-d$v,d$id))),
         estimates=rbind(Within=coef(v),Mundlak=coef(w),Omit=coef(miss)))
}

cf_check <- function(e) {
    d <- e$df
    # Rebuild the time indicators explicitly and use base-R IRLS.
    fs <- glm(y2~z+x+mean_z+mean_x+factor(time),binomial("probit"),
              data=d,control=glm.control(epsilon=1e-11))
    stopifnot(fs$converged)
    a <- 2*d$y2-1
    t <- a*predict(fs,type="link")
    d$r <- a*exp(dnorm(t,log=TRUE)-pnorm(t,log.p=TRUE))
    full <- fepois(y1~y2+r+x|id+time,d,notes=FALSE)
    diff <- max(abs(coef(full)-coef(e$m_cf)))
    stopifnot(diff<1e-5)
    # Use the identical 499 samples, freezing the first-stage fit only.
    frozen <- function(k) {
        set.seed(1000+k)
        units <- sample(e$n_i,e$n_i,replace=TRUE)
        i <- as.vector(outer(seq_len(e$n_t),e$n_t*(units-1),"+"))
        b <- d[i,]
        b$id <- rep(seq_along(units),each=e$n_t)
        m <- fepois(y1~y2+r+x|id+time,b,notes=FALSE)
        stopifnot(isTRUE(m$convStatus))
        unname(coef(m)[1:2])
    }
    coeff <- vapply(mclapply(1:499,frozen,mc.cores=5),identity,numeric(2))
    stopifnot(all(is.finite(coeff)))
    list(naive=unname(coef(e$m_naive)[1]),diff=diff,
         results=cbind(estimate=coef(e$m_cf)[1:2],iid=se(e$m_cf)[1:2],
          frozen=apply(coeff,1,sd),refit=apply(e$boot,2,sd)),
         changed=apply(e$boot-t(coeff),2,sd))
}

# Direct conditional criterion. No unit dummy is optimized.
cf_profile <- function(y,X,id) {
    stopifnot(all(id==as.integer(id)),all(sort(unique(id))==seq_len(max(id))))
    group <- function(x) rowsum(x,id,reorder=TRUE)
    n <- as.numeric(group(y))
    a <- numeric(ncol(X))
    for (step in 1:50) {
        v <- as.numeric(X%*%a)
        w <- exp(v)
        denom <- as.numeric(group(w))
        p <- w/denom[id]
        mu <- n[id]*p
        center <- X-group(p*X)[id,,drop=FALSE]
        g <- drop(crossprod(X,mu-y))
        H <- crossprod(center,mu*center)
        inc <- drop(solve(H,g))
        score <- max(abs(g))/sum(n)
        if (score<1e-11) break
        # Backtrack on the profiled loss, allowing roundoff at convergence.
        obj <- sum(n*log(denom))-sum(y*v)
        ok <- FALSE
        for (k in 0:30) {
            test <- a-inc/2^k
            z <- as.numeric(X%*%test)
            new <- sum(n*log(group(exp(z))))-sum(y*z)
            if (is.finite(new) && new<=obj+1e-12*(1+abs(obj))) {
                a <- test
                ok <- TRUE
                break
            }
        }
        stopifnot(ok)
    }
    stopifnot(score<1e-11,max(abs(group(mu)-n))<1e-9)
    list(b=a,score=score,steps=step,zeros=sum(n==0),H=H)
}

cf_independent <- function(e) {
    d <- e$df
    X <- model.matrix(~z+x+mean_z+mean_x+factor(time),d)
    W <- model.matrix(~x+factor(time),d)[,-1]
    naive <- cf_profile(d$y1,cbind(d$y2,W),d$id)
    fit <- function(j) {
        if (j==0) ix <- seq_len(nrow(d)) else {
            set.seed(1000+j)
            u <- sample.int(e$n_i,e$n_i,replace=TRUE)
            ix <- as.vector(outer(seq_len(e$n_t),e$n_t*(u-1),"+"))
        }
        # The copied five-row groups receive consecutive new IDs.
        D <- d$y2[ix]
        p <- glm.fit(X[ix,],D,family=binomial("probit"),control=glm.control(epsilon=1e-11))
        stopifnot(p$converged)
        sign <- 2*D-1
        t <- sign*p$linear.predictors
        r <- sign*exp(dnorm(t,log=TRUE)-pnorm(t,log.p=TRUE))
        m <- cf_profile(d$y1[ix],cbind(D,r,W[ix,]),d$id)
        c(m$b[1:2],m$score,m$steps,m$zeros)
    }
    boot <- t(vapply(mclapply(0:499,fit,mc.cores=5),identity,numeric(5)))
    errors <- abs(boot[,1:2]-rbind(coef(e$m_cf)[1:2],e$boot))
    stopifnot(max(abs(naive$b[1]-coef(e$m_naive)[1]),errors)<1e-4,naive$zeros==13)
    list(max_error=apply(errors,2,max),max_score=max(boot[,3]),
         max_steps=max(boot[,4]),zeros=boot[1,5],sd=apply(boot[-1,1:2],2,sd))
}

cf_examples <- function() {
    # Nine equally likely cells in row order.
    z <- rep(-1:1,each=3)
    v <- rep(-1:1,3)
    D <- z+v
    Y <- c(1,2,0,0,1,2,2,0,1)
    stopifnot(all(tapply(Y,D,mean)==1),all(tapply(Y,z,mean)==1),
              all(tapply(Y,v,mean)==1),all(tapply(D,z,mean)==-1:1),
              abs(mean((Y-1)*D*v^2)-2/9)<1e-12)
    # Orthogonal Gaussian projection residual, instrument cosh(E).
    integral <- function(f) integrate(function(t) dnorm(t)*f(t),-14,14,
                                       rel.tol=1e-12,abs.tol=1e-12)$value
    a <- integral(function(t) t*cosh(t))
    b <- integral(function(t) exp(t)*cosh(t))-integral(exp)*integral(cosh)
    stopifnot(abs(a)<1e-11,abs(b-(exp(1)-1)^2/2)<1e-11)
    # Exact conditional means in the two-sign example.
    d <- expand.grid(z=c(-1,1),v=c(-1,1))
    d$D <- d$z+d$v
    d$m <- exp(.8*d$D)*ifelse(d$z==1,5/4,1)
    pars <- unname(coef(lm(log(m)~D+v,d)))
    k <- log(5/4)/2
    stopifnot(max(abs(pars-c(k,.8+k,-k)))<1e-12)
    c(exclusion=mean((Y-1)*D*v^2),linear=a,exponential=b,slope=pars[2],residual=pars[3])
}
