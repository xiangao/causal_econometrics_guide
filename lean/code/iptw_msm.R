# Chapter 18, Equation 2. Order histories by A0 + 2*A1.
iptw_cells <- data.frame(a=c(0,1,0,1),b=c(0,0,1,1),
                         row.names=c("00","10","01","11"))

iptw_contrast <- function(w,y) {
    stopifnot(length(w)==4,all(w>0))
    X <- cbind(1,iptw_cells$a,iptw_cells$b)
    b <- drop(solve(crossprod(X,w*X),crossprod(X,w*y)))
    gap <- sum(c(1,-1,-1,1)*y)*(1/w[1]-1/w[4])/sum(1/w)
    sat <- y[4]-y[1]
    stopifnot(abs(b[2]+b[3]-sat-gap)<1e-10)
    setNames(c(b[2:3],sum(b[2:3]),sat,gap),
             c("early","late","additive","direct","gap"))
}

# For a given baseline x, orient the intermediate shock toward B=b.
# The cap binds below a calculable threshold in the oriented shock.
# Split the inner integral there, integrating the constant-weight part
# with normal probabilities and truncated first moments.
iptw_population <- function(order=32L,tail=.01) {
    g <- statmod::gauss.quad(order,"legendre")
    parts <- function(l,u) {
        h <- (u-l)/2
        list(x=as.vector(outer(h,g$nodes)+(l+u)/2),
             w=as.vector(outer(h,g$weights)))
    }
    integrate_path <- function(j,q=1,cap=0) {
        a <- iptw_cells$a[j]
        b <- iptw_cells$b[j]
        sa <- 2*a-1
        sb <- 2*b-1
        cuts <- seq(-10,10,by=2)
        if (cap>q) {
            hinge <- (.5+sa*qlogis(q/cap))/.8
            cuts <- sort(unique(c(cuts,hinge[abs(hinge)<10])))
        }
        gx <- parts(head(cuts,-1),tail(cuts,-1))
        x <- gx$x
        wx <- gx$w*dnorm(x)
        p <- plogis(sa*(-.5+.8*x))
        h <- sb*(-.5+.8*(.5*x+a))
        loc <- a+.5*b+.75*x
        v0 <- if (cap==0) rep(10,length(x)) else
            pmin(10,pmax(-10,(qlogis(pmin(1,q/(p*cap)))-h)/.8))
        # The inner variable v is sb times the original shock.
        gv <- parts(rep(-10,length(x)),v0)
        v <- gv$x
        z <- wx*gv$w*dnorm(v)
        e <- p*plogis(h+.8*v)
        y <- loc+.5*sb*v
        tailmass <- sum(z*e)
        if (cap==0) return(tailmass)
        high <- pnorm(v0,lower.tail=FALSE)
        mass <- cap*tailmass+q*sum(wx*high)
        num <- cap*sum(z*e*y)+q*sum(wx*(loc*high+.5*sb*dnorm(v0)))
        c(tail=tailmass,mass=mass,mean=num/mass)
    }
    q <- vapply(1:4,integrate_path,numeric(1))
    stopifnot(abs(sum(q)-1)<1e-8)
    value <- function(cut) t(vapply(1:4,function(j) integrate_path(j,q[j],cut),numeric(3)))
    score <- function(cut) sum(value(cut)[,"tail"])-tail
    cap <- uniroot(score,c(.3,15),tol=1e-12,check.conv=TRUE)$root
    z <- value(cap)
    stopifnot(abs(sum(z[,"tail"])-tail)<1e-10,all(z[,"mass"]<q))
    truth <- iptw_cells$a+iptw_cells$b/2
    rownames(z) <- rownames(iptw_cells)
    fit <- iptw_contrast(z[,"mass"],z[,"mean"])
    stopifnot(z[1,"mean"]<0,z[4,"mean"]>1.5)
    list(cap=cap,table=cbind(q,truth,z),fit=fit)
}

iptw_book <- function(book="~/projects/books/causal_econometrics_guide") {
    suppressPackageStartupMessages({library(survey);library(broom)})
    book <- path.expand(book)
    f <- readLines(file.path(book,"g-methods.qmd"),warn=FALSE)
    env <- new.env(parent=globalenv())
    cache <- new.env(parent=globalenv())
    env$tibble <- tibble::tibble
    for (label in c("dgp","iptw","msm","msm-history-contrast")) {
        start <- which(f %in% c(paste0("#| label: ",label),paste0("```{r ",label,"}")))
        end <- min(which(f=="```" & seq_along(f)>start))
        stopifnot(length(start)==1L,start<end)
        invisible(capture.output(eval(parse(text=f[(start+1):(end-1)]),env)))
        if (label=="msm-history-contrast") next
        rdx <- Sys.glob(file.path(book,"g-methods_cache/html",paste0(label,"_*.rdx")))
        stopifnot(length(rdx)==1)
        lazyLoad(sub("\\.rdx$","",rdx),envir=cache)
    }
    compare <- function(k,fun) {
        x <- fun(env[[k]])
        y <- fun(cache[[k]])
        stopifnot(length(x)>0,length(x)==length(y))
        max(abs(x-y))
    }
    models <- c("msm_fit","msm_untrimmed")
    env$cache_error <- max(vapply(c("sw","sw_trimmed"),compare,numeric(1),fun=identity),
        vapply(c("n0_fit","n1_fit","d0_fit","d1_fit",models),compare,numeric(1),fun=coef),
        vapply(models,compare,numeric(1),fun=vcov))
    stopifnot(identical(as.data.frame(env$df),as.data.frame(cache$df)),
              env$cache_error<1e-10,env$n==5000)
    env
}

iptw_prop <- function(X,y) {
    b <- rep(0,ncol(X))
    for (j in 1:25) {
        p <- plogis(drop(X%*%b))
        delta <- drop(solve(crossprod(X,X*(p*(1-p))),crossprod(X,y-p)))
        if (max(abs(delta))<1e-11) return(ifelse(y==1,p,1-p))
        b <- b+delta
    }
    stop("Logit failed to converge")
}

iptw_weights <- function(x,a,l,b) {
    q <- tabulate(1+a+2*b,4)/length(a)
    stopifnot(all(q>0))
    q[1+a+2*b]/(iptw_prop(cbind(1,x),a)*iptw_prop(cbind(1,a,x,l),b))
}

iptw_est <- function(a,b,y,w,cut) {
    n <- length(y)
    X <- cbind(1,a,b)
    h <- 1+a+2*b
    one <- function(v) {
        z <- rowsum(cbind(v,v*y),h)
        out <- iptw_contrast(z[,1],z[,2]/z[,1])
        J <- crossprod(X,X*v)
        r <- y-drop(X%*%solve(J,crossprod(X,v*y)))
        s <- v*r*drop(X%*%solve(J,c(0,1,1)))
        c(out,se=sqrt(sum(s^2)*n/(n-1)),share=sum(s[w>cut]^2)/sum(s^2))
    }
    rbind(raw=one(w),cap=one(pmin(w,cut)))
}

iptw_sample <- function(e) {
    w <- with(e$df,iptw_weights(L0,A0,L1,A1))
    cut <- unname(quantile(w,.99))
    result <- with(e$df,iptw_est(A0,A1,Y,w,cut))
    check <- function(f,v) {
        c(unname(coef(f)[2:3]),unname(e$history_contrast(v,f)),
          sqrt(sum(vcov(f)[2:3,2:3])))
    }
    delta <- rbind(check(e$msm_untrimmed,e$sw),check(e$msm_fit,e$sw_trimmed))-result[,1:6]
    stopifnot(max(abs(delta))<1e-7,max(abs(w-e$sw))<1e-6,sum(w>cut)==50)
    list(result=result,cut=cut,weight_error=max(abs(w-e$sw)),fit_error=max(abs(delta)))
}

iptw_replicate <- function(k,d=NULL,n=5000L) {
    if (is.null(d)) {
        set.seed(182000+k)
        x <- rnorm(n)
        a <- rbinom(n,1,plogis(-.5+.8*x))
        l <- .5*x+a+rnorm(n)
        b <- rbinom(n,1,plogis(-.5+.8*l))
        y <- .5*(x+a+l+b)+rnorm(n)
    } else {
        set.seed(181000+k)
        i <- sample.int(nrow(d),replace=TRUE)
        x <- d$L0[i]
        a <- d$A0[i]
        l <- d$L1[i]
        b <- d$A1[i]
        y <- d$Y[i]
    }
    w <- iptw_weights(x,a,l,b)
    cut <- unname(quantile(w,.99))
    fit <- iptw_est(a,b,y,w,cut)
    if (is.null(d)) {
        return(c(fit[,"additive"],direct=fit["cap","direct"],cut=cut,
                 raw_se=fit["raw","se"],cap_se=fit["cap","se"]))
    }
    fixed <- iptw_est(a,b,y,d$sw_untrimmed[i],max(d$sw_trimmed))
    c(fit[,"additive"],frozen_raw=fixed[1,"additive"],frozen_cap=fixed[2,"additive"],
      shift=fit[2,"additive"]-fit[1,"additive"],cut=cut)
}

iptw_runs <- function(B,d=NULL) {
    r <- parallel::mclapply(seq_len(B),iptw_replicate,d=d,mc.cores=4,mc.set.seed=FALSE)
    stopifnot(all(vapply(r,is.numeric,logical(1))))
    z <- do.call(rbind,r)
    stopifnot(nrow(z)==B,all(is.finite(z)))
    z
}
