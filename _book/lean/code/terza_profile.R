# Chapter 17. Use the same first-stage estimation and level convention as demo-r.
terza_data <- function(book="~/projects/books/causal_econometrics_guide") {
    library(fixest)
    library(parallel)
    setFixest_nthreads(1)
    lines <- readLines(file.path(path.expand(book),"poisson-iv.qmd"),warn=FALSE)
    i <- which(lines=="```{r demo-r}")
    j <- which(startsWith(lines,"# 5. Cluster bootstrap"))
    stopifnot(length(i)==1L,length(j)==1L,j>i)
    e <- new.env(parent=globalenv())
    invisible(capture.output(eval(parse(text=lines[(i+1):(j-1)]),envir=e)))
    e$df$latent <- .8*e$z+.5*e$x+e$c_i
    e$df$alpha <- e$a_i
    stopifnot(nrow(e$df)==2500,all(e$df$y2==(e$df$latent+e$v2>=0)),
              all.equal(as.numeric(e$lambda),exp(.5+.8*e$df$y2+.4*e$x+e$a_i+.2*e$v2))==TRUE)
    e
}

terza_index <- function(d) {
    fs <- feglm(y2~z+x+mean_z+mean_x|time,data=d,family=binomial(probit),notes=FALSE)
    eta <- as.numeric(predict(fs,type="link"))
    stopifnot(fs$convStatus,length(eta)==nrow(d),all(is.finite(eta)))
    eta
}

mills <- function(t) exp(dnorm(t,log=TRUE)-pnorm(t,log.p=TRUE))
terza_offset <- function(t,s,r) r*r/2+pnorm(t+s*r,log.p=TRUE)-pnorm(t,log.p=TRUE)
terza_slope <- function(t,s,r) r+s*mills(t+s*r)

# Keep complete rows for probit. Only positive count totals enter the profile.
terza_design <- function(d,eta,y=d$y1) {
    keep <- ave(y,d$id,FUN=sum)>0
    X <- model.matrix(~y2+x+factor(time),d)[keep,-1,drop=FALSE]
    s <- 2*d$y2[keep]-1
    id <- as.integer(factor(d$id[keep]))
    n <- nrow(X)
    group <- function(z) rowsum(z,id,reorder=TRUE)
    size <- as.numeric(group(rep(1,n)))
    W <- X-(group(X)/size)[id,,drop=FALSE]
    qrW <- qr(W)
    stopifnot(qrW$rank==ncol(X))
    residual <- function(v) qr.resid(qrW,v-(group(v)/size)[id])
    list(X=X,id=id,group=group,y=y[keep],total=drop(group(y[keep])),s=s,t=s*eta[keep],
         keep=keep,residual=residual)
}

terza_rank <- function(o) {
    w <- o$residual(terza_slope(o$t,o$s,0))
    w <- w/sum(abs(w))
    grid <- seq(-2,2,length.out=401)
    rate <- vapply(grid,function(r) sum(w*terza_slope(o$t,o$s,r)),numeric(1))
    balance <- max(abs(o$group(w)),abs(crossprod(o$X,w)))
    margin <- min(rate)-.005*sum(abs(w))
    stopifnot(balance<1e-10,margin>0)
    c(balance=balance,min_slope=min(rate),margin=margin)
}

# Solve the inner profile by Newton steps on the six common coefficients.
# Subtract a common constant from each log-sum to avoid exponent overflow.
terza_fit <- function(o,r,start=NULL,linear=FALSE,cert=FALSE) {
    X <- o$X
    y <- o$y
    T <- o$total
    id <- o$id
    group <- o$group
    a <- if (is.null(start)) numeric(ncol(X)) else start
    offset <- if (linear) r*o$s*mills(o$t) else terza_offset(o$t,o$s,r)
    grad <- if (linear) o$s*mills(o$t) else terza_slope(o$t,o$s,r)
    value <- function(a) {
        v <- as.numeric(X%*%a)+offset
        v <- v-max(v)
        w <- exp(v)
        den <- drop(group(w))
        logp <- v-log(den[id])
        list(loss=-sum(y*logp),logp=logp,p=w/den[id])
    }
    p <- value(a)
    for (it in 1:50) {
        mu <- T[id]*p$p
        Z <- X-group(p$p*X)[id,,drop=FALSE]
        g <- drop(crossprod(X,mu-y))
        H <- crossprod(Z,Z*mu)
        step <- drop(solve(H,g))
        if (max(abs(step))<1e-10) break
        ok <- FALSE
        for (k in 0:28) {
            b <- a-step/2^k
            q <- value(b)
            if (is.finite(q$loss) && q$loss<=p$loss+1e-10) {
                ok <- TRUE
                break
            }
        }
        stopifnot(ok)
        p <- q
        a <- b
    }
    stopifnot(max(abs(step))<1e-10,all(mu>0))
    out <- list(loss=p$loss,b=a,score=sum((mu-y)*grad),mu=mu,
                step=max(abs(step)),balanced=max(abs(g)))
    if (!cert) return(out)
    # One linear projection enforces the control moments up to floating point.
    m <- mu*(1-drop(Z%*%step))
    bal <- max(abs(group(m-y)),abs(crossprod(X,m-y)))
    base <- -sum(m*log(m/T[id])) + sum((m-y)*offset)
    stopifnot(all(m>0),bal<1e-8,abs(base-p$loss)<1e-6)
    c(base=base,rate=sum((m-y)*grad),negative=sum(pmax(0,y-m)),balance=bal,
      gap=abs(base-p$loss),loss=p$loss)
}

terza_root <- function(o,linear=FALSE) {
    score <- function(r) terza_fit(o,r,linear=linear)$score
    z <- uniroot(score,c(-2,2),tol=1e-10,check.conv=TRUE)
    m <- terza_fit(o,z$root,linear=linear)
    stopifnot(abs(m$score)<1e-6)
    c(alpha=unname(m$b[1]),rho=z$root,x=unname(m$b[2]),loss=m$loss,score=m$score)
}

terza_cover <- function(o,inc,workers=4L) {
    upper <- inc[["loss"]]
    center <- 0
    radius <- 2
    leaves <- list()
    for (level in 1:22) {
        fits <- mclapply(center,function(r) terza_fit(o,r,cert=TRUE),
                         mc.cores=min(workers,length(center)))
        stopifnot(all(vapply(fits,is.numeric,logical(1))))
        a <- do.call(rbind,fits)
        bound <- a[,"base"]-abs(a[,"rate"])*radius-a[,"negative"]*radius^2/2
        active <- bound<=upper+1e-8
        all <- data.frame(lo=center-radius,hi=center+radius,bound,
                          balance=a[,"balance"],gap=a[,"gap"],active)
        stopifnot(any(active),min(a[,"loss"])>=upper-1e-8)
        leaves[[level]] <- if (level<22) all[!active,] else all
        radius <- radius/2
        center <- c(center[active]-radius,center[active]+radius)
    }
    leaf <- do.call(rbind,leaves)
    leaf <- leaf[order(leaf$lo),]
    stopifnot(min(leaf$lo)==-2,max(leaf$hi)==2,all(leaf$lo[-1]==head(leaf$hi,-1)),
              any(leaf$active & leaf$lo<=inc[["rho"]] & inc[["rho"]]<=leaf$hi))
    c(cells=nrow(leaf),retained=sum(leaf$active),left=min(leaf$lo[leaf$active]),
      right=max(leaf$hi[leaf$active]),gap=upper-min(leaf$bound),
      max_balance=max(leaf$balance),max_duality_gap=max(leaf$gap))
}

terza_boot <- function(e,B=499L,workers=5L) {
    d <- e$df
    stopifnot(identical(d$id,rep(1:500,each=5)),identical(d$time,rep(1:5,500)))
    one <- function(k) {
        set.seed(1000+k)
        draw <- sample.int(500,500,replace=TRUE)
        ix <- as.vector(outer(1:5,5*(draw-1),"+"))
        b <- d[ix,]
        b$id <- d$id
        o <- terza_design(b,terza_index(b))
        z <- terza_root(o)
        gr <- coef(e$cf_fit(b))[c("y2","r2")]
        c(z[1:2],gr)
    }
    res <- mclapply(seq_len(B),one,mc.cores=workers,mc.set.seed=FALSE)
    stopifnot(all(vapply(res,is.numeric,logical(1))))
    res <- do.call(rbind,res)
    stopifnot(all(is.finite(res)),nrow(res)==B)
    res
}

terza_crosscheck <- function(e,eta,o,z,g) {
    d <- e$df
    s <- 2*d$y2-1
    fit <- function(r,drop=FALSE) {
        # Direct upper/lower tails rather than the signed-index helper.
        tail <- function(q) ifelse(s>0,pnorm(q,log.p=TRUE),
                                    pnorm(q,lower.tail=FALSE,log.p=TRUE))
        off <- tail(eta+r)-tail(eta)+if (drop) 0 else r*r/2
        f <- fepois(y1~y2+x|id+time,data=d,offset=off,glm.tol=1e-11,
                    fixef.tol=1e-9,notes=FALSE)
        stopifnot(f$convStatus,nobs(f)==length(o$y))
        f
    }
    r <- z[["rho"]]
    opt <- optimize(function(v) -as.numeric(logLik(fit(v))),c(-2,2),tol=1e-9)
    f <- fit(r)
    m <- terza_fit(o,r)
    compare <- function(a,b) max(abs(unname(a)-unname(b)))
    err <- c(rho=abs(opt$minimum-r),slopes=compare(coef(f),m$b[1:2]),
             fitted=compare(fitted(f),m$mu),constant=compare(fitted(f),fitted(fit(r,TRUE))),
             naive=compare(coef(e$m_naive),terza_fit(o,0)$b[1:2]),
             linear=compare(coef(e$m_cf),g[1:3]),
             difference=abs(as.numeric(logLik(f)-logLik(e$m_cf))-(g[["loss"]]-m$loss)))
    stopifnot(max(err)<1e-5)
    err
}

terza_integral <- function() {
    check <- function(s,x,r) {
        f <- function(v) exp(dnorm(v,log=TRUE)+r*v)
        l <- if (s>0) -x else -Inf
        u <- if (s>0) Inf else -x
        z <- integrate(f,l,u,abs.tol=1e-22,rel.tol=1e-12)$value
        log(z)-pnorm(s*x,log.p=TRUE)-terza_offset(s*x,s,r)
    }
    g <- expand.grid(s=c(-1,1),x=c(-4,-1,0,1,4),r=c(-2,-.2,0,.2,2))
    err <- max(abs(do.call(mapply,c(list(FUN=check),g))))
    stopifnot(err<1e-10)
    err
}

terza_error <- function(d,eta,r=.2) {
    s <- 2*d$y2-1
    x <- d$latent
    k <- terza_offset(s*x,s,r)
    rem <- k-r*s*mills(s*x)
    stage <- abs(k-terza_offset(s*eta,s,r))
    total <- abs(k-r*s*mills(s*eta))
    stopifnot(min(rem)>0,max(rem)<r*r/2,all(stage<=abs(r)*abs(x-eta)+1e-12),
              all(total<=r*r/2+abs(r)*abs(x-eta)+1e-12))
    c(linearization=max(rem),index=max(stage),combined=max(total),
      bound=max(r*r/2+abs(r)*abs(x-eta)))
}
