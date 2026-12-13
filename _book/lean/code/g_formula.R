# Chapter 18, Equation 1. Reproduce the R book's chunks and compare caches.
gf_book <- function(book="~/projects/books/causal_econometrics_guide") {
    book <- path.expand(book)
    file <- readLines(file.path(book,"g-methods.qmd"),warn=FALSE)
    env <- new.env(parent=globalenv())
    cache <- new.env(parent=globalenv())
    env$tibble <- tibble::tibble
    for (label in c("dgp","gformula","gformula-partial")) {
        start <- which(file==paste0("#| label: ",label))
        end <- min(which(file=="```" & seq_along(file)>start))
        stopifnot(length(start)==1L,start<end)
        invisible(capture.output(eval(parse(text=file[(start+1):(end-1)]),env)))
        rdx <- Sys.glob(file.path(book,"g-methods_cache/html",paste0(label,"_*.rdx")))
        stopifnot(length(rdx)==1)
        lazyLoad(sub("\\.rdx$","",rdx),envir=cache)
    }
    diffs <- c(vapply(c("naive_no_L1","naive_with_L1","mod_L1","mod_Y"),
                      function(k) max(abs(coef(env[[k]])-coef(cache[[k]]))),numeric(1)),
               vapply(c("E_Y11","E_Y00","E_Y10","g_effect"),
                      function(k) abs(env[[k]]-cache[[k]]),numeric(1)))
    stopifnot(identical(as.data.frame(env$df),as.data.frame(cache$df)),
              max(diffs)<1e-10,env$n==5000,env$B==100)
    env$cache_error <- max(diffs)
    env
}

gf_sample <- function(e) {
    d <- e$df
    y <- coef(e$mod_Y)
    l <- coef(e$mod_L1)
    short <- coef(e$naive_no_L1)
    stopifnot(max(abs(coef(e$naive_with_L1)[names(y)]-y))<1e-12)
    a <- unname(y["A0"])
    b <- unname(y["A1"])
    c1 <- unname(y["L1"])
    k <- unname(l["A0"])
    pi <- unname(coef(lm(A1~A0+L0,data=d))["A0"])
    gamma <- unname(coef(lm(L1~A0+L0+A1,data=d))["A1"])
    plug <- a+b+c1*k
    R <- resid(lm(A0~L0,data=d))
    S <- resid(lm(A1~L0+A0,data=d))
    direct <- c(sum(R*d$A1)/sum(R^2),sum(S*d$L1)/sum(S^2))
    error <- max(abs(direct-c(pi,gamma)),
                 abs(short["A1"]-(b+c1*gamma)),
                 abs(short["A0"]-(a+c1*k-c1*gamma*pi)),
                 abs(sum(short[c("A0","A1")])-plug-c1*gamma*(1-pi)))
    stopifnot(error<1e-11)
    list(pi=pi,gamma=gamma,plug=plug,separate=a+c1*k,blocked=c1*k,
         omitted=c1*gamma*(1-pi),error=error,
         slopes=rbind(Omit=c(short[c("A0","A1")],sum(short[c("A0","A1")])),
                      Include=c(a,b,a+b),Regimes=c(a+c1*k,b,plug)))
}

gf_simulation <- function(e,sample) {
    y <- coef(e$mod_Y)
    base <- e$df
    g <- function(a,b,err=0) {
        L <- predict(e$mod_L1,newdata=transform(base,A0=a))+err
        mean(predict(e$mod_Y,newdata=transform(base,A0=a,L1=L,A1=b)))
    }
    exact <- c(g(1,1),g(1,0),g(0,0))
    book <- c(e$E_Y11,e$E_Y10,e$E_Y00)
    N <- e$n*e$B
    set.seed(99)
    u <- matrix(rnorm(2*N),ncol=2)
    # Resetting seed 99 reuses the entire (1,1) stream for (1,0).
    scale <- sigma(e$mod_L1)*unname(y["L1"])
    mc <- scale*colMeans(u)[c(1,1,2)]
    err <- sigma(e$mod_L1)*u[seq_len(e$n),1]
    paired <- g(1,1,err)-g(0,0,err)
    stopifnot(max(abs(book-exact-mc))<1e-11,
              abs(exact[1]-exact[3]-sample$plug)<1e-12,
              abs(exact[2]-exact[3]-sample$separate)<1e-12,
              abs(paired-sample$plug)<1e-12,
              abs(book[1]-book[2]-y["A1"])<1e-12)
    list(means=cbind(exact,book,mc),error=mc[1]-mc[3],sd=abs(scale)*sqrt(2/N),
         paired=paired)
}

# Integrate both Bernoulli assignments exactly and the two independent
# Gaussian covariates by product Gauss-Hermite quadrature.
gf_population <- function(order) {
    gh <- statmod::gauss.quad.prob(order,"normal")
    grid <- expand.grid(i=seq_len(order),j=seq_len(order),a=0:1,b=0:1)
    x <- gh$nodes[grid$i]
    v <- gh$nodes[grid$j]
    a <- grid$a
    b <- grid$b
    l <- .5*x+a+v
    y <- .5*(a+b+l+x)
    p <- function(t) plogis(-.5+.8*t)
    w <- gh$weights[grid$i]*gh$weights[grid$j]*dbinom(a,1,p(x))*dbinom(b,1,p(l))
    avg <- function(u) sum(w*u)
    fit <- function(Z,Y) drop(solve(crossprod(Z,w*Z),crossprod(Z,w*Y)))
    X <- cbind(1,x)
    A <- cbind(X,a)
    B <- cbind(A,b)
    R <- a-drop(X%*%fit(X,a))
    S <- b-drop(A%*%fit(A,b))
    pi <- avg(R*b)/avg(R^2)
    gamma <- avg(S*l)/avg(S^2)
    small <- fit(B,y)[3:4]
    full <- fit(cbind(B,l),y)[3:5]
    delta <- p(l)-p(v+.5)
    sel <- v*(p(l)-p(.5*x+a))
    stopifnot(abs(sum(w)-1)<1e-12,abs(avg(x*x)-1)<1e-11,
              abs(avg(R*b)-avg(R*delta))<1e-10,abs(avg(S*l)-avg(sel))<1e-10,
              avg(R*R)>=avg(p(x)*(1-p(x)))-1e-12,
              avg(p(x)*(1-p(x)))>=.13,pi<1,gamma>0,
              max(abs(full-.5))<1e-11,
              max(abs(small-c(1-.5*gamma*pi,.5+.5*gamma)))<1e-10,
              abs(sum(small)-1.5-.5*gamma*(1-pi))<1e-10)
    c(pi=pi,gamma=gamma,early=unname(small[1]),late=unname(small[2]),
      total=sum(small),adjusted=sum(full[1:2]),selection=avg(sel),
      first_noise=avg(p(x)*(1-p(x))),residual=avg(R*R))
}

# Pointwise integration examples. Use the sample's estimated distribution
# of L1 and a separate binary L1 with a logistic conditional mean.
gf_curvature <- function(e) {
    mu <- predict(e$mod_L1,newdata=transform(e$df,A0=1))
    s <- sigma(e$mod_L1)
    p <- plogis(mu)
    beta <- .35
    nodes <- statmod::gauss.quad.prob(20,"normal")
    calc <- function(f) drop(vapply(nodes$nodes,function(u) f(mu+s*u),
                                     numeric(length(mu)))%*%nodes$weights-f(mu))
    linear <- calc(function(x) 2+.5*x+beta*1*x)
    curved <- calc(function(x) 2+.5*x+beta*1*x^2)
    discrete <- function(f) (1-p)*f(0)+p*f(1)-f(p)
    bin <- discrete(function(x) 2+.5*x+beta*x)
    bin_curve <- discrete(function(x) 2+.5*x+beta*x^2)
    stopifnot(max(abs(linear),abs(bin),abs(curved-beta*s^2),
                  abs(bin_curve-beta*p*(1-p)))<1e-11)
    c(continuous_affine=max(abs(linear)),continuous_square=mean(curved),
      binary_affine=max(abs(bin)),binary_square=mean(bin_curve))
}

# Independent samples from the exact simulation equations. No simulation
# noise in the fitted g-formula. Each worker owns its replicate's seed.
gf_repeated <- function(n=5000L,B=1000L,workers=4L) {
    one <- function(k) {
        set.seed(180000+k)
        x <- rnorm(n)
        a <- rbinom(n,1,plogis(-.5+.8*x))
        l <- .5*x+a+rnorm(n)
        b <- rbinom(n,1,plogis(-.5+.8*l))
        y <- .5*(a+b+l+x)+rnorm(n)
        A <- cbind(1,x,a)
        Z <- cbind(A,b)
        full <- lm.fit(cbind(Z,l),y)$coefficients
        short <- lm.fit(Z,y)$coefficients
        k0 <- lm.fit(A,l)$coefficients[3]
        # The two outcome slopes form the controlled contrast.
        c(Omit=sum(short[3:4]),Include=sum(full[3:4]),
          Regimes=unname(sum(full[3:4])+full[5]*k0))
    }
    result <- parallel::mclapply(seq_len(B),one,mc.cores=workers,mc.set.seed=FALSE)
    stopifnot(all(vapply(result,is.numeric,logical(1))))
    sims <- do.call(rbind,result)
    stopifnot(all(is.finite(sims)))
    spread <- apply(sims,2,sd)
    cbind(average=colMeans(sims),sd=spread,mcse=spread/sqrt(B))
}
