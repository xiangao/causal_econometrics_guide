# Chapter 18. ltmle two-regimen analysis, package version 1.3-0.
lt_book <- function(book="~/projects/books/causal_econometrics_guide") {
    suppressPackageStartupMessages(library(ltmle))
    book <- path.expand(book)
    f <- readLines(file.path(book,"g-methods.qmd"),warn=FALSE)
    env <- new.env(parent=globalenv())
    cache <- new.env(parent=globalenv())
    env$tibble <- tibble::tibble
    for (label in c("dgp","ltmle","ltmle-contrast")) {
        start <- which(f==paste0("#| label: ",label))
        end <- min(which(f=="```" & seq_along(f)>start))
        stopifnot(length(start)==1L,start<end)
        invisible(capture.output(suppressMessages(eval(parse(text=f[(start+1):(end-1)]),env))))
        rdx <- Sys.glob(file.path(book,"g-methods_cache/html",paste0(label,"_*.rdx")))
        stopifnot(length(rdx)==1)
        lazyLoad(sub("\\.rdx$","",rdx),envir=cache)
    }
    err <- function(name,fields) {
        getnum <- function(e) unlist(e[[name]][fields])
        x <- getnum(cache)
        y <- getnum(env)
        stopifnot(length(x)>0,length(x)==length(y))
        max(abs(x-y))
    }
    common <- c("Qstar","cum.g","cum.g.unbounded","IC")
    env$err <- max(err("ltmle_fit",c(common,"estimates")),
                   err("ltmle_contrast",c(common,"beta","IC.iptw","beta.iptw")))
    stopifnot(identical(as.data.frame(cache$df),as.data.frame(env$df)),env$err<1e-9)
    env
}

# Joint logit parameterization. First column changes both arms.
lt_rows <- function(f) {
    p <- plogis(c(sum(f$beta),f$beta[1]))
    d <- p*(1-p)
    r <- attr(f$transformOutcome,"Yrange")
    D <- diff(r)*cbind(always=d[1]*rowSums(f$IC),never=d[2]*f$IC[,1])
    list(mu=setNames(r[1]+diff(r)*p,c("always","never")),D=D)
}

lt_benchmark <- function() {
    a <- c(1,0)
    c0 <- (2*a-1)/2
    t <- -.8*(2*a-1)
    k <- c0+t*a
    first <- 1+exp(c0+t^2/2)
    last <- first+exp(k+((t/2)^2+t^2)/2)+exp(c0+k+((1.5*t)^2+t^2)/2)
    data.frame(first,last,variance=.75^2+first/4+last,row.names=c("always","never"))
}

# Separate Newton solves for fractional logistic means and offset coefficients.
lt_logit <- function(X,y) {
    b <- numeric(ncol(X))
    for (k in 1:35) {
        p <- plogis(drop(X%*%b))
        step <- drop(solve(crossprod(X,X*(p*(1-p))),crossprod(X,y-p)))
        if (max(abs(step))<1e-11) return(b)
        b <- b+step
    }
    stop("Fractional logit failed")
}

lt_update <- function(off,y,w) {
    b <- 0
    for (k in 1:35) {
        p <- plogis(off+b)
        step <- sum(w*(y-p))/sum(w*p*(1-p))
        if (abs(step)<1e-12) return(p)
        b <- b+step
    }
    stop("Fluctuation failed")
}

lt_setup <- function(x,a,m,b,y) {
    r <- range(y)
    s <- diff(r)
    u <- (y-r[1])/s
    X <- cbind(1,x)
    M <- cbind(X,a,m)
    g0 <- lt_logit(X,a)
    g1 <- lt_logit(M,b)
    yfit <- lt_logit(cbind(M,b),u)
    arm <- function(j) {
        new <- cbind(X,j,m)
        p <- plogis((2*j-1)*drop(X%*%g0))
        g <- p*plogis((2*j-1)*drop(new%*%g1))
        path <- (a==j & b==j)
        off <- drop(cbind(new,j)%*%yfit)
        function(bound=0.01,update=TRUE) {
            w <- (a==j)/pmax(p,bound)
            h <- path/pmax(g,bound)
            Q <- if (update) lt_update(off,u,h) else plogis(off)
            bfit <- lt_logit(cbind(X,a),Q)
            start <- drop(cbind(X,j)%*%bfit)
            B <- if (update) lt_update(start,Q,w) else plogis(start)
            R <- s*cbind(early=w*(Q-B),late=h*(u-Q))
            mu <- r[1]+s*mean(B)
            list(mu=mu,D=s*(B-mean(B))+rowSums(R),B=B,Q=Q,
                 p=p,g=g,residual=colMeans(R),iptw=weighted.mean(y,h),
                 hit=sum(w>0 & p<bound)+sum(path & g<bound))
        }
    }
    on <- arm(1)
    off <- arm(0)
    function(bound=.01,update=TRUE) {
        f <- on(bound,update)
        g <- off(bound,update)
        D <- cbind(always=f$D,never=g$D)
        list(mu=c(always=f$mu,never=g$mu),effect=f$mu-g$mu,
             se=sd(f$D-g$D)/sqrt(length(x)),D=D,hit=f$hit+g$hit,
             iptw=f$iptw-g$iptw,arms=list(f,g))
    }
}

lt_draw <- function(k,n=5000) {
    set.seed(183000+k)
    x <- rnorm(n)
    a <- rbinom(n,1,plogis(-.5+.8*x))
    v <- rnorm(n)
    m <- .5*x+a+v
    b <- rbinom(n,1,plogis(-.5+.8*m))
    e <- rnorm(n)
    y <- .5*(x+a+m+b)+e
    data.frame(L0=x,A0=a,L1=m,A1=b,Y=y)
}

lt_oracle <- function(d) {
    with(d,{
        p <- plogis((2*A0-1)*(-.5+.8*L0))
        g <- p*plogis((2*A1-1)*(-.5+.8*L1))
        V <- L1-L0/2-A0
        E <- Y-(L0+A0+L1+A1)/2
        (2*A0-1)*(V/(2*p)+(A0==A1)*E/g)
    })
}

lt_rep <- function(k) {
    d <- lt_draw(k)
    f <- with(d,lt_setup(L0,A0,L1,A1,Y))
    v <- lt_oracle(d)
    one <- function(b) {
        z <- f(b)
        c(effect=z$effect,se=z$se,hit=z$hit)
    }
    rbind(oracle=c(1.5+mean(v),sd(v)/sqrt(nrow(d)),0),
          unbounded=one(0),book=one(.01),higher=one(.05))
}

lt_mc <- function(B=1000) {
    z <- parallel::mclapply(seq_len(B),lt_rep,mc.cores=4,mc.set.seed=FALSE)
    stopifnot(all(vapply(z,is.matrix,logical(1))))
    a <- simplify2array(z)
    stopifnot(all(is.finite(a)),dim(a)[3]==B)
    a
}

lt_summary <- function(a) {
    t(apply(a,1,function(z) {
        b <- z[1,]
        se <- z[2,]
        c(mean=mean(b),sd=sd(b),meanSE=mean(se),
          cover=mean(abs(b-1.5)<=qnorm(.975)*se),
          anyBound=mean(z[3,]>0),meanHits=mean(z[3,]),
          rmsGap=sqrt(mean((b-a["oracle",1,])^2)))
    }))
}

lt_call <- function(d,bound=.01,gcomp=FALSE) {
    suppressMessages(ltmle::ltmle(data=d,Anodes=c("A0","A1"),Lnodes=c("L0","L1"),
        Ynodes="Y",abar=list(treatment=c(1,1),control=c(0,0)),gbounds=c(bound,1),
        gcomp=gcomp,estimate.time=FALSE))
}

lt_compare <- function(f,z) {
    p <- lt_rows(f)
    fit <- summary(f)$effect.measures
    m <- fit$ATE
    hit <- sum(f$cum.g.used & f$cum.g.unbounded<f$cum.g)
    stopifnot(is.null(f$variance.estimate),hit==z$hit)
    err <- c(mean=max(abs(p$mu-z$mu)),row=max(abs(p$D-z$D)),SE=abs(m$std.dev-z$se),
             CI=max(abs(m$CI-(z$effect+c(-1,1)*qnorm(.975)*z$se))),
             iptw=abs(z$iptw-summary(f,estimator="iptw")$effect.measures$ATE$estimate))
    extra <- sapply(1:2,function(j) {
        arm <- z$arms[[j]]
        c(first=max(abs(f$cum.g.unbounded[,1,j]-arm$p)),
          joint=max(abs(f$cum.g.unbounded[,2,j]-arm$g)),
          Qstar=max(abs(f$Qstar[,j,1]-arm$B)),score=max(abs(arm$residual)))
    })
    c(hit=hit,err,apply(extra,1,max))
}

lt_checks <- function(e,a) {
    d <- e$ltmle_data
    fit <- with(d,lt_setup(L0,A0,L1,A1,Y))
    book <- lt_compare(e$ltmle_contrast,fit())
    cases <- head(which(a["book",3,]>0),6L)
    test <- function(j) {
        x <- lt_draw(j)
        f <- with(x,lt_setup(L0,A0,L1,A1,Y))
        lt_compare(lt_call(x),f())
    }
    flagged <- FALSE
    high <- withCallingHandlers(lt_call(d,.05),warning=function(w) {
        if (grepl("positivity violations",conditionMessage(w),fixed=TRUE)) {
            flagged <<- TRUE
            invokeRestart("muffleWarning")
        }
    })
    rows <- rbind(book,lt_compare(high,fit(.05)),
                  do.call(rbind,parallel::mclapply(cases,test,mc.cores=4)))
    rownames(rows) <- c("book","higher",paste0("draw",cases))
    g <- summary(lt_call(d,gcomp=TRUE))$effect.measures$ATE$estimate
    single <- unname(e$ltmle_fit$estimates["tmle"])
    stopifnot(abs(g-fit(update=FALSE)$effect)<1e-6,abs(single-fit()$mu[1])<1e-6)
    stopifnot(flagged,all(rows[3:8,"hit"]>0),max(rows[,"row"])<5e-6,
              max(rows[,c("mean","SE","CI","iptw","first","joint","Qstar")])<1e-7,
              max(rows[,"score"])<1e-9)
    list(rows=rows,g=g,single=single,warning=flagged)
}

# Recover individual residuals with the package's own coefficients.
lt_recover <- function(d,f) {
    r <- attr(f$transformOutcome,"Yrange")
    x <- d$L0
    m <- d$L1
    Y <- (d$Y-r[1])/diff(r)
    parts <- function(j) {
        a <- 2-j
        co <- f$fit$Q[[j]]
        offset <- function(nm) sum(coef(f$fit$Qstar[[nm]])[1:(1+a)])
        Q <- plogis(drop(cbind(1,x,a,m,a)%*%co$Y[,1])+offset("Y"))
        B <- plogis(drop(cbind(1,x,a)%*%co$L1[,1])+offset("L1"))
        stopifnot(max(abs(B-f$Qstar[,j,1]))<1e-10)
        R <- diff(r)*cbind(first=(d$A0==a)*(Q-B)/f$cum.g[,1,j],
            last=(d$A0==a & d$A1==a)*(Y-Q)/f$cum.g[,2,j])
        cbind(base=diff(r)*(B-mean(B)),R)
    }
    on <- parts(1)
    off <- parts(2)
    reconstructed <- cbind(rowSums(on),rowSums(off))
    err <- max(abs(reconstructed-lt_rows(f)$D))
    list(on=on,off=off,errors=rbind(always=colMeans(on),never=colMeans(off)),
         row_error=err)
}
