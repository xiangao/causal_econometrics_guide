# Chapter 15. Rerun the stored-data examples using the chapter source.
bartik_book <- function(book="~/projects/books/causal_econometrics_guide") {
    library(tidyverse)
    library(fixest)
    library(knitr)
    setFixest_nthreads(1)
    cur <- setwd(path.expand(book))
    on.exit(setwd(cur))
    lines <- readLines("shift-share-iv.qmd",warn=FALSE)
    env <- new.env(parent=globalenv())
    keys <- list("sim-data"=c("df","shares","shocks","beta_true"),
                 "naive-ols"=c("ols","ivss"),
                 "rotemberg"=c("alpha","beta_k","contribution"),
                 "bad-shares"=c("shares_bad","alpha_bad","X_bad","Y_bad","ivss_bad","ivss_loo"))
    for (name in names(keys)) {
        start <- which(lines==paste0("#| label: ",name))
        stopifnot(length(start)==1L)
        end <- min(which(seq_along(lines)>start & lines=="```"))
        invisible(capture.output(eval(parse(text=lines[(start+1):(end-1)]),envir=env)))
        file <- Sys.glob(file.path("shift-share-iv_cache/html",paste0(name,"_*.rdb")))
        stopifnot(length(file)==1L)
        cache <- new.env()
        lazyLoad(sub("[.]rdb$","",file),envir=cache)
        for (k in keys[[name]]) {
            a <- env[[k]]
            b <- cache[[k]]
            stopifnot(!is.null(a),!is.null(b))
            if (inherits(a,"fixest")) {
                a <- c(coef(a),sqrt(diag(vcov(a))))
                b <- c(coef(b),sqrt(diag(vcov(b))))
            }
            stopifnot(isTRUE(all.equal(a,b,check.attributes=FALSE,tolerance=1e-10)))
        }
    }
    env
}

# Work in raw regional units here. Use the regional weights in all projections.
bartik_fit <- function(S,g,x,y,w=rep(1,nrow(S)),Z=matrix(1,nrow(S),1)) {
    m <- drop(crossprod(w,S))
    stopifnot(all(S>=0),all(m>0),all(w>0),length(g)==ncol(S))
    partial <- function(v) lm.wfit(Z,v,w)$residuals
    r <- partial(cbind(x,y))
    B <- drop(S%*%g)
    rb <- partial(B)
    regional <- drop(crossprod(w*rb,cbind(x,y)))
    L <- crossprod(S,w*r)
    E <- L/m
    agg <- drop(crossprod(m*g,E))
    stopifnot(max(abs(agg-regional))<1e-8)
    iv <- function(q) unname(q[2]/q[1])
    unweighted <- drop(crossprod(g-mean(g),E))
    with_intercept <- drop(crossprod(m*(g-weighted.mean(g,m)),E))
    estimate <- iv(regional)
    h <- L[,2]-estimate*L[,1]
    # Shock-level IV with an intercept, HC0, before any df adjustment.
    centered <- g-weighted.mean(g,m)
    bhj <- sqrt(sum((centered*h)^2))/abs(with_intercept[1])
    c(region=estimate,weighted=iv(agg),intercept=iv(with_intercept),
      unweighted=iv(unweighted),HC0=unname(bhj))
}

bartik_design <- function(S,g,x,y,truth=.5) {
    center <- function(x) x-mean(x)
    F <- scale(S,center=TRUE,scale=FALSE)
    B <- drop(F%*%g)
    v <- center(x)-B
    u <- center(y-truth*x)
    P <- crossprod(F)
    r <- drop(crossprod(F,u))
    a <- drop(crossprod(F,v))
    stopifnot(max(abs(rowSums(S)-1))<1e-11,max(abs(sum(r)),abs(sum(a)))<1e-9)
    list(S=S,g=g,F=F,P=P,v=v,u=u,r=r,a=a,truth=truth)
}

bartik_models <- function(e) {
    s <- e$shares
    g <- e$shocks
    vb <- .3*e$u+e$bad_noise$noise_x
    ub <- e$u+.6*e$v+e$bad_noise$noise_y
    xm <- drop(s%*%g)+vb
    stopifnot(max(abs(drop(s%*%g)-e$df$B))<1e-11)
    D <- list(original=bartik_design(s,g,e$df$X,e$df$Y),
              matched=bartik_design(s,g,xm,.5*xm+ub),
              modified=bartik_design(e$shares_bad,g,e$X_bad,e$Y_bad))
    stopifnot(max(abs(D$matched$u-D$modified$u),abs(D$matched$v-D$modified$v))<1e-10)
    D
}

bartik_collapse <- function(e) {
    S <- e$shares
    g <- e$shocks
    x <- e$df$X
    y <- e$df$Y
    a <- bartik_fit(S,g,x,y)
    b <- bartik_fit(e$shares_bad,g,e$X_bad,e$Y_bad)
    stopifnot(abs(a[1]-coef(e$ivss)[2])<1e-10,abs(b[1]-coef(e$ivss_bad)[2])<1e-10)
    # Restrict the instrument to the first ten industries. Hold x and y fixed.
    W <- S[,1:10]
    q <- g[1:10]
    t <- rowSums(W)
    d <- bartik_fit(W,q,x,y)
    f <- bartik_fit(W,q,x,y,Z=cbind(1,t))
    stopifnot(max(abs(c(a[1]-a[3],b[1]-b[3],f[1]-f[3])))<1e-9)
    rbind(original=a,modified=b,ten=d,ten_control=f)
}

# Invert the spherical Gaussian shock test, allowing unbounded sets.
bartik_set <- function(d,level=.95) {
    g <- d$g
    x <- drop(d$P%*%g)+d$a
    y <- d$truth*x+d$r
    z <- g-mean(g)
    df <- length(g)-2
    q <- qt((1+level)/2,df)
    radius <- q^2*sum(z^2)/(df+q^2)
    cross <- function(v,w) sum(g*v)*sum(g*w)-radius*sum(v*w)
    A <- cross(x,x)
    B <- cross(x,y)
    C <- cross(y,y)
    det <- B^2-A*C
    stopifnot(A!=0,det>0)
    roots <- sort((B+c(-1,1)*sqrt(det))/A)
    check <- function(t) {
        w <- y-t*x
        a <- sum(w*g)
        se <- sqrt(sum(w^2)*sum((z-w*a/sum(w^2))^2)/df)
        abs(a/se)
    }
    stopifnot(max(abs(vapply(roots,check,0)-q))<1e-9)
    t <- check(d$truth)
    c(iv=sum(g*y)/sum(g*x),lo=roots[1],hi=roots[2],bounded=as.numeric(A>0),
      abs_t=t,p=2*pt(-t,df),stage=sum(diag(d$P)),sd=sqrt(sum(d$r^2)),
      industry1=unname(d$r[1])^2/sum(d$r^2),largest=max(d$r^2)/sum(d$r^2),
      effective=sum(d$r^2)^2/sum(d$r^4))
}

# Compress 500 regions to 20 shocks. No fitted regional residual is
# substituted for the fixed structural residual in the null tests.
bartik_draw <- function(d,G) {
    K <- nrow(G)
    N <- nrow(d$F)
    sq <- function(g) colSums(g^2)
    dot <- function(v) drop(crossprod(v,G))
    T <- d$P%*%G
    L <- T+d$a
    score <- dot(d$r)
    stage <- colSums(G*L)
    delta <- score/stage
    est <- d$truth+delta
    # Conventional homoskedastic second-stage residual standard error.
    b2 <- colSums(G*T)
    dx2 <- b2+2*dot(d$a)+sum(d$v^2)
    du <- score+sum(d$v*d$u)
    rss <- sum(d$u^2)-2*delta*du+delta^2*dx2
    iid <- sqrt(rss*b2/(N-2))
    # Shock-level sandwich with an exposure-weighted intercept.
    E <- d$r-sweep(L,2,delta,"*")
    centered <- sweep(G,2,dot(colMeans(d$S)),"-")
    hc0 <- sqrt(sq(E*centered))
    # Independent mean-zero shocks with known mean, unknown variances.
    null <- sqrt(sq(G*d$r))
    # Unknown common shock mean and variance under Gaussian assignment.
    zz <- sq(sweep(G,2,colMeans(G),"-"))
    q <- qt(.975,K-2)
    H <- zz*q^2/(K-2+q^2)
    sd <- sqrt(sum(d$r^2))
    normal <- qnorm(.975)
    cbind(estimate=est,stage=stage,score=score,iid=abs(score)<=normal*iid,
          shock_hc0=abs(score)<=normal*hc0,null_normal=abs(score)<=normal*null,
          known=abs(score)<=normal*sd,student=score^2<=H*sd^2,
          bounded=stage^2>H*sq(L),null_var=null^2,iid_se=iid/abs(stage),
          shock_se=hc0/abs(stage),t=score/sqrt((sd^2*zz-score^2)/(K-2)))
}

bartik_check <- function(D,e) {
    set.seed(150)
    fresh <- matrix(rnorm(100),20)
    for (i in names(D)) {
        d <- D[[i]]
        G <- cbind(d$g,fresh)
        obs <- bartik_draw(d,G)
        if (i!="matched") {
            fit <- if (i=="original") e$ivss else e$ivss_bad
            stopifnot(abs(obs[1,"estimate"]-coef(fit)[2])<1e-10,
                      abs(obs[1,"iid_se"]-se(fit)[2])<1e-10)
        }
        # Validate the compressed calculation against two direct 2SLS
        # regressions and a separate shock regression for the t statistic.
        for (j in seq_len(ncol(G))) {
            g <- G[,j]
            B <- drop(d$F%*%g)
            x <- B+d$v
            y <- d$truth*x+d$u
            region <- feols(y ~ 1 | x ~ B,data=data.frame(x,y,B))
            m <- colSums(d$S)
            Z <- crossprod(d$S,cbind(x,y))/m
            shock <- feols(y ~ 1 | x ~ g,data=data.frame(g,x=Z[,1],y=Z[,2],m),
                           weights=~m,vcov="hetero",ssc=ssc(K.adj=FALSE))
            t <- coef(summary(lm(g~d$r)))[2,3]
            stopifnot(max(abs(c(coef(region)[2],coef(shock)[2])-obs[j,"estimate"]))<1e-9,
                abs(se(region)[2]-obs[j,"iid_se"])<1e-9,
                abs(se(shock)[2]-obs[j,"shock_se"])<1e-9,
                abs(t-obs[j,"t"])<1e-9,
                obs[j,"student"]==(abs(t)<=qt(.975,18)))
        }
        stopifnot(obs[1,"student"]==(bartik_set(d)["p"]>=.05))
    }
    invisible(TRUE)
}

bartik_ols <- function(d) {
    v <- d$v
    u <- d$u
    x <- drop(d$F%*%d$g)+v
    c(sample_var=var(x),sample_cov=cov(x,u),ols=d$truth+cov(x,u)/var(x),
      design_var=var(v)+sum(diag(d$P))/(length(v)-1),design_cov=cov(v,u),
      root=d$truth+sum(v*u)/(sum(v^2)+sum(diag(d$P))))
}

bartik_sim <- function(D,per_worker=12500L) {
    run <- function(k) {
        set.seed(15500L+k)
        G <- matrix(rnorm(20L*per_worker),20L)
        lapply(D,bartik_draw,G=G)
    }
    blocks <- parallel::mclapply(1:4,run,mc.cores=4,mc.set.seed=FALSE)
    stopifnot(all(vapply(blocks,is.list,TRUE)))
    summarize <- function(i) {
        a <- do.call(rbind,lapply(blocks,"[[",i))
        stopifnot(nrow(a)==4*per_worker,all(is.finite(a)))
        pass <- a[,c("iid","shock_hc0","null_normal","known","student","bounded")]
        c(stage=mean(a[,"stage"]),mean_score=mean(a[,"score"]),sd=sd(a[,"score"]),
          mean_null_var=mean(a[,"null_var"]),true_var=sum(D[[i]]$r^2),
          median=median(a[,"estimate"]),error_over_quarter=mean(abs(a[,"estimate"]-.5)>.25),
          colMeans(pass),max_mcse=max(apply(pass,2,sd))/sqrt(nrow(a)))
    }
    t(vapply(names(D),summarize,numeric(14)))
}

# Enumerate the signs by forming the two half sums. Count both ties.
bartik_sign <- function(d,t) {
    x <- drop(d$P%*%d$g)+d$a
    v <- d$g*(d$r+(d$truth-t)*x)
    halves <- function(x) Reduce(function(y,a) c(y+a,y-a),x,init=0)
    a <- halves(v[1:10])
    b <- halves(v[11:20])
    diff <- abs(outer(a,b,"+"))-abs(sum(v))
    tol <- 1e-11*sum(abs(v))
    stopifnot(length(diff)==2^20,sum(abs(diff)<=tol)==2L,
              sum(abs(diff)<=100*tol)==2L)
    c(extreme=sum(diff>=-tol),p=mean(diff>=-tol))
}
