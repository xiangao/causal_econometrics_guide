# Chapter 20. Equations 1 to 14. No code in the book is changed.
med_source <- function(book="~/projects/books/causal_econometrics_guide") {
    lines <- readLines(file.path(book,"mediation.qmd"))
    env <- new.env(parent=globalenv())
    cache <- new.env(parent=globalenv())
    run <- function(i) {
        start <- grep(sprintf("^```\\{r med%d,",i),lines)
        stopifnot(length(start)==1L)
        end <- min(which(lines=="```" & seq_along(lines)>start))
        invisible(capture.output(eval(parse(text=lines[(start+1):(end-1)]),env)))
        db <- Sys.glob(file.path(book,"mediation_cache","html",sprintf("med%d_*.rdx",i)))
        stopifnot(length(db)==1)
        lazyLoad(sub("\\.rdx$","",db),cache)
    }
    run(1)
    run(2)
    sem <- function(e) {
        a <- lavaan::parameterEstimates(e$fit)
        setNames(a$est[match(c("a","b","c","bc","total"),a$label)],c("a","b","c","bc","total"))
    }
    fit <- sem(env)
    alt <- with(env$Data,.1*X+1.1*M+(Y-.3*X-.7*M)-.4*(M-.5*X))
    distance <- max(abs(alt-env$Y))
    stopifnot(distance<2e-15)
    stopifnot(max(abs(fit-sem(cache)))<1e-9)
    ols <- c(coef(lm(Y~X+M,data=env$Data))[2:3],coef(lm(M~X,data=env$Data))[2],
             fit["b"]*fit["c"],coef(lm(Y~X,data=env$Data))[2])
    stopifnot(max(abs(fit-ols))<1e-8)
    run(3)
    run(4)
    run(5)
    cde <- function(e) with(e,c(G=mean(Qbar_A1_M0-Qbar_A0_M0),
        IPW=mean(Y*(M==0)*(A/(P_A1_W*P_M0_A1_W)-(1-A)/(P_A0_W*P_M0_A0_W))),
        AIPW=aiptw_EY_A1_M0-aiptw_EY_A0_M0))
    est <- cde(env)
    stopifnot(identical(env$full_data,cache$full_data),max(abs(est-cde(cache)))<1e-12)
    run(6)
    nested <- function(e) with(e,c(mu00=E_Y0M0,mu01=E_Y0M1,mu10=E_Y1M0,mu11=E_Y1M1))
    mu <- nested(env)
    stopifnot(max(abs(mu-nested(cache)))<1e-12)
    product <- with(env,mean((PM1_A1_Wi-PM1_A0_Wi)*
        ((EY_A1_M1_Wi-EY_A1_M0_Wi)-(EY_A0_M1_Wi-EY_A0_M0_Wi))))
    stopifnot(abs(sum(mu*c(1,-1,-1,1))-product)<1e-12)
    check <- med_fit(env$full_data)
    stopifnot(max(abs(check[names(est)]-est))<1e-9,max(abs(check[names(mu)]-mu))<1e-9)
    list(paths=fit,distance=distance,cde=est,mu=mu,product=product,check=check)
}

med_orders <- function(x) {
    u <- unname(x[c("mu00","mu01","mu10","mu11")])
    rbind(treatment=c(direct=u[3]-u[1],indirect=u[4]-u[3],total=u[4]-u[1]),
          mediator=c(direct=u[4]-u[2],indirect=u[2]-u[1],total=u[4]-u[1]))
}

med_truth <- function(order=40L) {
    g <- statmod::gauss.quad.prob(order,"normal")
    w1 <- rep(g$nodes,each=order)
    w2 <- rep(g$nodes,times=order)
    weights <- as.vector(outer(g$weights,g$weights))
    avg <- function(x) sum(weights*x)
    pa <- plogis(-1+w1/2)
    pm <- function(a) plogis(-2+a/2+w2/3)
    q <- function(a,m) plogis(-1+a-m/2+(w1+w2)/3)
    nested <- function(a,b) (1-pm(b))*q(a,0)+pm(b)*q(a,1)
    ell <- function(a) avg(nested(a,0))
    mu <- c(mu00=ell(0),mu01=avg(nested(0,1)),mu10=ell(1),mu11=avg(nested(1,1)))
    interaction <- (q(1,1)-q(1,0))-(q(0,1)-q(0,0))
    product <- avg((pm(1)-pm(0))*interaction)
    stopifnot(abs(sum(mu*c(1,-1,-1,1))-product)<1e-12)
    pm0 <- avg((1-pa)*(1-pm(0))+pa*(1-pm(1)))
    qbar <- avg((1-pa)*nested(0,0)+pa*nested(1,1))
    drift <- function(a) avg((1-(1-pm(a))/pm0)*(qbar-q(a,0)))
    c0 <- avg(q(1,0)-q(0,0))
    c(cde0=c0,cde1=avg(q(1,1)-q(0,1)),mu,interaction=product,
      pooledY=qbar,pooledM0=pm0,bothWrong=c0+drift(1)-drift(0))
}

med_draw <- function(seed,n=5000L) {
    set.seed(seed)
    W1 <- rnorm(n)
    W2 <- rnorm(n)
    A <- rbinom(n,1,plogis(-1+W1/2))
    M <- rbinom(n,1,plogis(-2+A/2+W2/3))
    Y <- rbinom(n,1,plogis(-1+A-M/2+W1/3+W2/3))
    data.frame(W1,W2,A,M,Y)
}

med_fit <- function(d) with(d,{
    gl <- function(X,y) {
        a <- glm.fit(X,y,family=binomial())
        stopifnot(a$converged,a$rank==ncol(X),!a$boundary)
        unname(a$coefficients)
    }
    a <- gl(cbind(1,W1,W2),A)
    b <- gl(cbind(1,A,W1,W2),M)
    r <- gl(cbind(1,A,M,W1,W2),Y)
    pa <- plogis(a[1]+a[2]*W1+a[3]*W2)
    arm <- function(k) {
        q <- plogis(r[1]+r[2]*k+r[4]*W1+r[5]*W2)
        p <- plogis(-b[1]-b[2]*k-b[3]*W1-b[4]*W2)
        w <- (A==k & M==0)/(if(k) pa else 1-pa)
        aug <- function(y,m) mean(y+w*(Y-y)/m)
        c(G=mean(q),IPW=mean(w*Y/p),AIPW=aug(q,p),wrongQ=aug(mean(Y),p),
          wrongM=aug(q,mean(1-M)),bothWrong=aug(mean(Y),mean(1-M)))
    }
    r2 <- gl(cbind(1,A,M,W1,W2,A*M,M*W1),Y)
    b2 <- gl(cbind(1,A,W1,W2,A*W1,W1*W2),M)
    nested <- function(k,j) {
        q <- function(m) plogis(r2[1]+r2[2]*k+r2[3]*m+r2[4]*W1+r2[5]*W2+
                                r2[6]*k*m+r2[7]*m*W1)
        p <- plogis(b2[1]+b2[2]*j+b2[3]*W1+b2[4]*W2+b2[5]*j*W1+b2[6]*W1*W2)
        mean(q(0)*(1-p)+q(1)*p)
    }
    c(arm(1)-arm(0),mu00=nested(0,0),mu01=nested(0,1),mu10=nested(1,0),mu11=nested(1,1))
})

med_repeat <- function(reps=400L,workers=4L) {
    results <- parallel::mclapply(206000L+seq_len(reps),function(seed)
        med_fit(med_draw(seed)),mc.cores=workers,mc.set.seed=FALSE)
    stopifnot(all(vapply(results,is.numeric,logical(1))))
    ans <- do.call(rbind,results)
    stopifnot(all(is.finite(ans)))
    ans
}
