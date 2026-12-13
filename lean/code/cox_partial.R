# Chapter 19. Independent calculation of the Cox partial likelihood.
# Keep censored subjects tied with a failure in its risk set.
cox_rows <- function(d) {
    i <- order(d$time,decreasing=TRUE)
    y <- d$time[i]
    fail <- which(d$event[i]==1)
    group <- cumsum(!duplicated(y[fail]))
    count <- tabulate(group)
    end <- which(!duplicated(y,fromLast=TRUE))
    at <- end[cumsum(!duplicated(y))[fail]]
    list(x=cbind(trt=d$trt[i],age=d$age[i]-60,sex=d$sex[i]),fail=fail,
         group=group,count=count,at=at,frac=(sequence(count)-1)/count[group])
}

cox_eval <- function(z,b,efron=TRUE,second=TRUE) {
    x <- z$x
    lp <- drop(x%*%b)
    w <- exp(lp)
    f <- z$fail
    moments <- cbind(1,x)
    pairs <- which(upper.tri(matrix(0,3,3),diag=TRUE),arr.ind=TRUE)
    if (second) moments <- cbind(moments,x[,pairs[,1]]*x[,pairs[,2]])
    weighted <- moments*w
    sums <- apply(weighted,2,cumsum)[z$at,,drop=FALSE]
    if (efron) {
        tied <- rowsum(weighted[f,,drop=FALSE],z$group,reorder=FALSE)
        sums <- sums-z$frac*tied[z$group,,drop=FALSE]
    }
    den <- sums[,1]
    stopifnot(all(den>0))
    means <- sums[,2:4,drop=FALSE]/den
    score <- colSums(x[f,,drop=FALSE]-means)
    info <- NULL
    if (second) {
        info <- matrix(0,3,3)
        info[pairs] <- colSums(sums[,5:10,drop=FALSE]/den-means[,pairs[,1]]*means[,pairs[,2]])
        info[lower.tri(info)] <- t(info)[lower.tri(info)]
    }
    list(loglik=sum(lp[f]-log(den)),score=score,info=info)
}

cox_newton <- function(z,efron=TRUE) {
    b <- rep(0,3)
    for (step in 1:30) {
        a <- cox_eval(z,b,efron)
        if (max(abs(a$score))<1e-7) {
            stopifnot(min(eigen(a$info,symmetric=TRUE,only.values=TRUE)$values)>0)
            return(c(a,list(beta=b,steps=step-1,se=sqrt(diag(solve(a$info))))))
        }
        b <- b+drop(solve(a$info,a$score))
    }
    stop("score did not converge")
}

cox_book <- function(book="~/projects/books/causal_econometrics_guide") {
    suppressPackageStartupMessages({library(survival);library(broom);library(tidyverse)})
    book <- path.expand(book)
    e <- new.env(parent=globalenv())
    cache <- new.env(parent=globalenv())
    gen <- readLines(file.path(book,"data/gen_survival.R"))
    eval(parse(text=gen[seq_len(min(grep("^write.csv",gen))-1L)]),e)
    raw <- transform(e$df,age=e$age,time=e$time)
    csv <- e$df
    old <- setwd(book)
    on.exit(setwd(old))
    src <- readLines("survival-causal.qmd")
    for (k in c("dgp","cox")) {
        i <- which(src==paste0("#| label: ",k))
        j <- min(which(src=="```" & seq_along(src)>i))
        stopifnot(length(i)==1)
        invisible(capture.output(eval(parse(text=src[(i+1):(j-1)]),e)))
    }
    rdx <- Sys.glob("survival-causal_cache/html/cox_*.rdx")
    stopifnot(length(rdx)==1,identical(as.matrix(csv),as.matrix(e$df)))
    lazyLoad(sub("\\.rdx$","",rdx),envir=cache)
    f <- e$cox_fit
    oldfit <- cache$cox_fit
    err <- max(abs(c(coef(f)-coef(oldfit),vcov(f)-vcov(oldfit),f$loglik-oldfit$loglik)))
    stopifnot(err<1e-12,f$method=="efron",f$nevent==1010)
    z <- cox_rows(csv)
    fit <- cox_newton(z)
    check <- function(ref,efron) {
        b <- coef(ref)
        g <- cox_eval(z,b,efron)
        opt <- cox_newton(z,efron)
        c(loglik=max(abs(ref$loglik-c(cox_eval(z,rep(0,3),efron)$loglik[1],g$loglik))),
          score=max(abs(g$score)),covariance=max(abs(vcov(ref)-solve(g$info))),
          coefficient=max(abs(opt$beta-b)),se=max(abs(opt$se-sqrt(diag(vcov(ref))))))
    }
    br <- coxph(Surv(time,event)~trt+age+sex,data=csv,ties="breslow")
    checks <- rbind(Efron=check(f,TRUE),Breslow=check(br,FALSE))
    stopifnot(max(checks[,c(1,3:5)])<1e-7,max(checks[,2])<1e-3)
    # Numerical checks away from a stationary point.
    b <- c(-.31,.026,.26)
    v <- c(1,.07,-.3)
    h <- 1e-5
    g <- cox_eval(z,b)
    left <- cox_eval(z,b-h*v)
    right <- cox_eval(z,b+h*v)
    grad <- abs((right$loglik-left$loglik)/(2*h)-sum(g$score*v))
    curv <- max(abs((right$score-left$score)/(2*h)+g$info%*%v))
    stopifnot(grad<1e-5,curv<1e-5)
    times <- sort(unique(csv$time[csv$event==1]))
    tied <- times[tabulate(match(csv$time[csv$event==1],times))>1]
    j <- which(csv$time%in%tied & csv$event==1)
    stopifnot(!anyDuplicated(raw$time[raw$event==1]),length(tied)==4,length(j)==8)
    compare <- function(d,efron=TRUE) {
        a <- cox_newton(cox_rows(d),efron)
        c(unname(a$beta),exp(unname(a$beta[1])))
    }
    changes <- rbind(unrounded=compare(raw),ageOnly=compare(transform(raw,age=csv$age)),
                     timeOnly=compare(transform(raw,time=csv$time)),
                     recorded=compare(csv),Breslow=compare(csv,FALSE))
    colnames(changes) <- c("treatment","age","sex","HR")
    out <- cbind(beta=fit$beta,se=fit$se,ratio=exp(fit$beta),
                 lower=exp(fit$beta-qnorm(.975)*fit$se),upper=exp(fit$beta+qnorm(.975)*fit$se))
    rownames(out) <- colnames(z$x)
    list(checks=checks,cache=err,grad=grad,curv=curv,estimate=out,changes=changes,
         times=data.frame(recorded=tied,first=tapply(raw$time[j],csv$time[j],min),
                          second=tapply(raw$time[j],csv$time[j],max),row.names=NULL),
         eigen=eigen(fit$info,symmetric=TRUE)$values,steps=fit$steps)
}

cox_draw <- function(seed,n=1500) {
    set.seed(seed)
    age <- rnorm(n,60,10)
    sex <- rbinom(n,1,.5)
    trt <- rbinom(n,1,plogis(-1+.03*(age-60)+.4*sex))
    eta <- -.4*trt+.03*(age-60)+.3*sex
    t <- (-log(runif(n))/exp(eta))^(1/1.4)/.11
    ctime <- pmin(rexp(n,1/40),12)
    d <- data.frame(age,sex,trt,time=pmin(t,ctime),event=as.integer(t<=ctime))
    d
}

cox_trial <- function(seed,n=1500) {
    d <- cox_draw(seed,n)
    raw <- cox_newton(cox_rows(d))
    z <- cox_rows(transform(d,time=round(time,4),age=round(age,4)))
    rec <- cox_newton(z)
    br <- cox_newton(z,FALSE)
    one <- function(f) c(b=unname(f$beta[1]),se=f$se[1],cover=abs(unname(f$beta[1])+.4)<=qnorm(.975)*f$se[1])
    rbind(raw=one(raw),recorded=one(rec),Breslow=one(br))
}

cox_sim <- function(B=1000) {
    a <- parallel::mclapply(192000L+seq_len(B),cox_trial,mc.cores=4,mc.set.seed=FALSE)
    v <- simplify2array(a)
    stopifnot(is.numeric(v),all(is.finite(v)),all(dim(v)==c(3,3,B)))
    tab <- t(apply(v,1,function(z) {
        p <- mean(z["cover",])
        c(mean=mean(z["b",]),sd=sd(z["b",]),meanSE=mean(z["se",]),
          coverage=p,mcse=sqrt(p*(1-p)/B))
    }))
    pair <- function(x) c(mean=mean(x),sd=sd(x),mcse=sd(x)/sqrt(B),maxAbs=max(abs(x)))
    list(draws=v,tab=tab,change=rbind(rounding=pair(v[2,1,]-v[1,1,]),ties=pair(v[3,1,]-v[2,1,])))
}

# Repeat the first 1,000 rounded fits using the package solver, then
# hold the design fixed and extend by 9,000 independent samples.
cox_package <- function(seed) {
    d <- cox_draw(seed)
    y <- survival::Surv(round(d$time,4),d$event)
    x <- cbind(trt=d$trt,age=round(d$age,4),sex=d$sex)
    f <- survival::coxph.fit(x,y,strata=NULL,offset=NULL,init=NULL,
        control=survival::coxph.control(),weights=NULL,method="efron",
        rownames=NULL,resid=FALSE,nocenter=c(-1,0,1))
    b <- unname(f$coefficients[1])
    se <- sqrt(f$var[1,1])
    c(b=b,se=se,cover=abs(b+.4)<=qnorm(.975)*se)
}

cox_extend <- function(s) {
    a <- do.call(cbind,parallel::mclapply(192000L+seq_len(10000),cox_package,
              mc.cores=4,mc.set.seed=FALSE))
    stopifnot(is.numeric(a),all(is.finite(a)),ncol(a)==10000)
    err <- apply(abs(s$draws[2,,]-a[,1:1000]),1,max)
    stopifnot(err["b"]<1e-5,err["se"]<1e-5,err["cover"]==0)
    describe <- function(j) {
        p <- mean(a["cover",j])
        c(n=length(j),mean=mean(a["b",j]),sd=sd(a["b",j]),meanSE=mean(a["se",j]),
          coverage=p,mcse=sqrt(p*(1-p)/length(j)))
    }
    list(err=err,tab=rbind(initial=describe(1:1000),additional=describe(1001:10000),
                            full=describe(1:10000)))
}
