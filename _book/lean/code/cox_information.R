# Chapter 19. Population and sample information for the unrounded model.
# Source cox_partial.R first. Measure age in decades from age 60.
cox_population <- function(order=32,limit=10) {
    rule <- statmod::gauss.quad(order,"legendre")
    x <- expand.grid(k=seq_len(order),left=seq(-limit,limit-2,2),sex=0:1,trt=0:1)
    a <- x$left+1+rule$nodes[x$k]
    X <- cbind(trt=x$trt,decade=a,sex=x$sex)
    prob <- plogis(-1+.3*a+.4*x$sex)
    law <- rule$weights[x$k]*dnorm(a)*.5*dbinom(x$trt,1,prob)
    rate <- exp(drop(X%*%c(-.4,.3,.3)))
    H <- matrix(0,3,3)
    events <- 0
    for (i in seq_len(order)) {
        s <- (1+rule$nodes[i])/2
        t <- 12*s^5
        u <- 1.32^1.4*s^7
        du <- 7*1.32^1.4*s^6*rule$weights[i]/2
        w <- law*rate*exp(-u*rate-t/40)
        residual <- sweep(X,2,colSums(w*X)/sum(w))
        H <- H+du*crossprod(sqrt(w)*residual)
        events <- events+du*sum(w)
    }
    list(H=H,events=events,variance=solve(H)[1,1])
}

cox_information <- function(n,seed,H) {
    d <- cox_draw(seed,n)
    z <- cox_rows(d)
    stopifnot(all(z$count==1L))
    z$x[,2] <- z$x[,2]/10
    b <- c(-.4,.3,.3)
    w <- exp(drop(z$x%*%b))
    means <- apply(w*z$x,2,cumsum)[z$at,,drop=FALSE]/cumsum(w)[z$at]
    residual <- z$x[z$fail,,drop=FALSE]-means
    score <- colSums(residual)/sqrt(n)
    Q <- crossprod(residual)/n
    truth <- cox_eval(z,b,FALSE)
    stopifnot(max(abs(sqrt(n)*score-truth$score))<1e-8)
    fit <- cox_newton(z,FALSE)
    linear <- unname(solve(H,score)[1])
    delta <- sqrt(n)*(fit$beta[1]-b[1])
    se <- sqrt(n)*fit$se[1]
    c(events=mean(d$event),Q=sum((Q-H)^2),truth=sum((truth$info/n-H)^2),
      fit=sum((fit$info/n-H)^2),remainder=(delta-linear)^2,delta=delta,
      se=se,covered=as.numeric(abs(delta)<=qnorm(.975)*se))
}

cox_study <- function(H,reps=1000L,workers=4L) {
    sizes <- c(500,1500,6000)
    tasks <- expand.grid(n=sizes,rep=seq_len(reps))
    draws <- parallel::mclapply(seq_len(nrow(tasks)), function(i)
        cox_information(tasks$n[i],202000+i,H),mc.cores=workers,mc.set.seed=FALSE)
    stopifnot(all(vapply(draws,is.numeric,logical(1))))
    y <- do.call(rbind,draws)
    stopifnot(all(is.finite(y)))
    out <- t(vapply(sizes,function(n) {
        a <- y[tasks$n==n,,drop=FALSE]
        v <- colMeans(a)
        c(n=n,v[1],sqrt(v[2:5]),sd=sd(a[,"delta"]),v[7:8])
    },numeric(9)))
    out
}
