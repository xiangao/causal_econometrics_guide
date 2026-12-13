# Chapter 19. Recreate the simulation in memory before either write.csv call.
km_book <- function(book="~/projects/books/causal_econometrics_guide") {
    suppressPackageStartupMessages({library(tidyverse);library(survival);library(survminer)})
    book <- path.expand(book)
    grDevices::pdf(NULL)
    on.exit(grDevices::dev.off())
    old <- setwd(book)
    on.exit(setwd(old),add=TRUE)
    gen <- readLines("data/gen_survival.R",warn=FALSE)
    end <- min(grep("^write.csv",gen))-1L
    latent <- new.env(parent=globalenv())
    eval(parse(text=gen[1:end]),latent)
    f <- readLines("survival-causal.qmd",warn=FALSE)
    env <- new.env(parent=globalenv())
    cache <- new.env(parent=globalenv())
    for (label in c("dgp","km","rmst","rmst-ipw","ipcw")) {
        start <- which(f==paste0("#| label: ",label))
        end <- min(which(f=="```" & seq_along(f)>start))
        stopifnot(length(start)==1L,start<end)
        invisible(capture.output(eval(parse(text=f[(start+1):(end-1)]),env)))
        if (label=="dgp") {
            stopifnot(identical(as.matrix(env$df),as.matrix(latent$df)))
        }
        rdx <- Sys.glob(file.path(book,"survival-causal_cache/html",paste0(label,"_*.rdx")))
        stopifnot(length(rdx)==1)
        lazyLoad(sub("\\.rdx$","",rdx),envir=cache)
    }
    err <- function(k,fields) {
        x <- unlist(unclass(env[[k]])[fields])
        y <- unlist(unclass(cache[[k]])[fields])
        stopifnot(length(x)>0,length(x)==length(y))
        max(abs(x-y))
    }
    km <- c("time","n.risk","n.event","n.censor","surv","std.err")
    env$err <- max(err("km_fit",km),err("km_ipw",km),err("df",c("ps","ipw")),
                   err("df_sub",c("ipcw")),abs(env$r1-cache$r1),abs(env$r0-cache$r0),
                   abs(env$rmst_trt-cache$rmst_trt),abs(env$rmst_ctrl-cache$rmst_ctrl))
    stopifnot(env$err<1e-9,env$n==1500)
    env$latent <- latent
    env
}

# A row for every distinct observed time. Everyone tied is at risk.
km_grid <- function(time,event,w) {
    stopifnot(all(w>0),all(time>=0),all(event %in% 0:1))
    ord <- order(time)
    t <- time[ord]
    ties <- cumsum(!duplicated(t))
    count <- rowsum(cbind(w*event,w*(1-event))[ord,],ties,reorder=FALSE)
    d <- count[,1]
    c <- count[,2]
    r <- rev(cumsum(rev(d+c)))
    s <- cumprod(1-d/r)
    g <- cumprod(1-ifelse(c==0,0,c/(r-d)))
    before <- c(1,head(g,-1L))
    ipcw <- 1-cumsum(d/before)/r[1]
    wrong <- c(1,head(cumprod(1-c/r),-1L))
    naive <- 1-cumsum(d/wrong)/r[1]
    stopifnot(max(abs(ipcw-s))<1e-10,max(abs(s*g-(r-d-c)/r[1]))<1e-10)
    data.frame(time=unique(t),risk=r,events=d,censors=c,survival=s,
               before=before,after=g,ipcw=ipcw,wrong=naive,row.names=NULL)
}

km_at <- function(g,tau) {
    j <- findInterval(tau,g$time)
    s <- c(1,g$survival)[j+1]
    area <- sum(diff(c(0,g$time[seq_len(j)],tau))*c(1,g$survival[seq_len(j)]))
    c(survival=s,risk=1-s,rmst=area,wrong=c(1,g$wrong)[j+1]-s)
}

km_eval <- function(e) {
    d <- e$df
    w <- list(crude=rep(1,nrow(d)),capped=d$ipw,uncapped=ifelse(d$trt==1,1/d$ps,1/(1-d$ps)))
    cmp <- NULL
    arms <- function(name) {
        f <- switch(name,crude=e$km_fit,capped=e$km_ipw,
                    uncapped=survival::survfit(survival::Surv(time,event)~trt,data=d,weights=w[[name]]))
        rows <- lapply(0:1,function(a) {
            i <- d$trt==a
            g <- km_grid(d$time[i],d$event[i],w[[name]][i])
            j <- rep(seq_along(f$strata),f$strata)==a+1
            stopifnot(nrow(g)==sum(j))
            err <- abs(as.matrix(g[,1:5])-cbind(f$time[j],f$n.risk[j],f$n.event[j],
                                                   f$n.censor[j],f$surv[j]))
            cmp <<- rbind(cmp,c(arm=a,grid=nrow(g),apply(err,2,max),
                                 ipcw=max(abs(g$ipcw-g$survival))))
            c(km_at(g,5),year12=tail(g$survival,1))
        })
        rbind(control=rows[[1]],treated=rows[[2]],difference=rows[[2]]-rows[[1]])
    }
    out <- lapply(names(w),arms)
    names(out) <- names(w)
    rownames(cmp) <- paste(rep(names(w),each=2),rep(0:1,3))
    stopifnot(max(cmp[,3:8])<1e-8,
              max(abs(out$crude[1:2,"rmst"]-c(e$rmst_ctrl,e$rmst_trt)))<1e-10)
    list(arms=out,error=cmp)
}

# Split the normal integral where the retained fraction reaches one.
km_population <- function(order=48L,tau=5) {
    g <- statmod::gauss.quad(order,"legendre")
    quad <- function(from,to) {
        h <- (to-from)/2
        list(x=as.vector(outer(h,g$nodes)+(from+to)/2),w=as.vector(outer(h,g$weights)))
    }
    pieces <- function(cut) {
        f <- function(a,b) {
            s <- 2*a-1
            x0 <- (s*qlogis(1/cut)+1-.4*b)/.3
            grid <- sort(unique(c(seq(-10,10,by=2),x0[abs(x0)<10])))
            q <- quad(head(grid,-1),tail(grid,-1))
            x <- q$x
            w <- .5*q$w*dnorm(x)
            p <- plogis(s*(-1+.3*x+.4*b))
            r <- exp(-.4*a+.3*x+.3*b)
            cbind(a,b,x,w,p,r)
        }
        do.call(rbind,lapply(0:1,function(a) rbind(f(a,0),f(a,1))))
    }
    prob <- function(cut) {
        z <- pieces(cut)
        sum(z[,"w"]*z[,"p"]*(z[,"p"]<1/cut))
    }
    cut <- uniroot(function(x) prob(x)-.01,c(1.1,20),tol=1e-12,check.conv=TRUE)$root
    z <- pieces(cut)
    stopifnot(abs(prob(cut)-.01)<1e-10,abs(sum(z[,"w"]*z[,"p"])-1)<1e-10)
    # Substitute t=tau*u^5 to integrate the Weibull powers at 0.
    q <- quad(0,1)
    t <- tau*q$x^5
    rmst <- drop(exp(-outer(z[,"r"],(.11*t)^1.4))%*%(5*tau*q$x^4*q$w))
    risk <- 1-exp(-(.11*tau)^1.4*z[,"r"])
    s12 <- exp(-(.11*12)^1.4*z[,"r"])
    out <- cbind(risk,rmst,s12)
    meanBy <- function(arm,wt) {
        u <- z[,"w"]*(z[,"a"]==arm)*wt
        drop(crossprod(u,out))/sum(u)
    }
    effects <- function(w) {
        a <- meanBy(1,w)
        b <- meanBy(0,w)
        c(control=b[1],treated=a[1],riskDiff=unname(a[1]-b[1]),
          control=b[2],treated=a[2],gain=unname(a[2]-b[2]),diff12=unname(a[3]-b[3]))
    }
    p <- z[,"p"]
    ans <- rbind(crude=effects(p),capped=effects(pmin(1,cut*p)),uncapped=effects(1))
    stopifnot(all(ans[1:2,"gain"]<=ans[3,"gain"]),all(ans[1:2,"riskDiff"]>=ans[3,"riskDiff"]))
    list(cut=cut,table=ans)
}

km_endpoint <- function(e) {
    d <- e$df
    l <- e$latent
    known <- function(t) d$time>t | (d$time==t & d$event==0)
    for (t in c(5,12)) stopifnot(all(known(t)==(l$Tlat>t & l$Ctime>=t)))
    stopifnot(!any(d$time==5),sum(known(12))==253,!any(d$time>12))
    tie <- which(d$time==.8994)
    stopifnot(length(tie)==2,all(d$trt[tie]==0),all(d$event[tie]==0:1),
              l$time[tie[1]]<l$time[tie[2]])
    toy <- km_grid(c(1,1,2,3),c(1,0,1,0),c(2,3,1,4))
    stopifnot(abs(toy$survival[2]-.64)<1e-12,abs(toy$wrong[2]-23/35)<1e-12)
    list(tie=data.frame(row=tie,exact=l$time[tie],recorded=d$time[tie],event=d$event[tie]),
         survivors=table(arm=d$trt[known(12)]),toy=toy)
}

# Independent samples on the original continuous time and age scales.
km_sample <- function(seed,n=1500L) {
    set.seed(seed)
    x <- rnorm(n)
    b <- rbinom(n,1,.5)
    a <- rbinom(n,1,plogis(-1+.3*x+.4*b))
    t <- (-log(runif(n))/exp(-.4*a+.3*x+.3*b))^(1/1.4)/.11
    ctime <- pmin(rexp(n,1/40),12)
    y <- pmin(t,ctime)
    event <- as.integer(t<=ctime)
    fit <- glm.fit(cbind(1,x,b),a,family=binomial())
    stopifnot(fit$converged)
    p <- fit$fitted.values
    w <- ifelse(a==1,1/p,1/(1-p))
    cap <- quantile(w,.99,names=FALSE)
    estimate <- function(weight) {
        arm <- function(j) {
            i <- a==j
            g <- km_grid(y[i],event[i],weight[i])
            unname(km_at(g,5)["rmst"])
        }
        arm(1)-arm(0)
    }
    c(crude=estimate(rep(1,n)),capped=estimate(pmin(w,cap)),uncapped=estimate(w))
}

km_simulation <- function(pop,B=1000L) {
    draws <- parallel::mclapply(191000L+seq_len(B),km_sample,mc.cores=4,mc.set.seed=FALSE)
    z <- do.call(rbind,draws)
    stopifnot(is.numeric(z),all(is.finite(z)),nrow(z)==B,identical(colnames(z),rownames(pop$table)))
    summarize <- function(x,target) c(target=target,mean=mean(x),sd=sd(x),mcse=sd(x)/sqrt(B))
    theta <- unname(pop$table[,"gain"])
    out <- t(vapply(1:3,function(j) summarize(z[,j],theta[j]),numeric(4)))
    rownames(out) <- colnames(z)
    rbind(out,paired=summarize(z[,2]-z[,3],theta[2]-theta[3]))
}
