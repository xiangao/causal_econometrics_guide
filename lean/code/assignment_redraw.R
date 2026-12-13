# Chapter 16. The assignment mechanism changes between the examples.
redraw_book <- function(book="~/projects/books/causal_econometrics_guide",replay=TRUE) {
    library(tidyverse)
    library(fixest)
    library(parallel)
    library(knitr)
    setFixest_nthreads(1)
    cur <- setwd(path.expand(book))
    on.exit(setwd(cur))
    lines <- readLines("recentered-instruments.qmd",warn=FALSE)
    env <- new.env(parent=globalenv())
    for (key in c("ri-adh","ri-adh-perm","ri-deworm")) {
        f <- Sys.glob(paste0("recentered-instruments_cache/html/",key,"_*.rdb"))
        stopifnot(length(f)==1L)
        cache <- new.env()
        lazyLoad(sub("[.]rdb$","",f),envir=cache)
        if (!replay) {
            for (k in ls(cache)) env[[k]] <- cache[[k]]
            next
        }
        start <- which(lines==paste0("#| label: ",key))
        stopifnot(length(start)==1L)
        end <- min(which(seq_along(lines)>start & lines=="```"))
        invisible(capture.output(eval(parse(text=lines[(start+1):(end-1)]),envir=env)))
        for (k in ls(cache)) {
            a <- env[[k]]
            b <- cache[[k]]
            if (is.function(b)) next
            if (k=="fits") {
                pull <- function(fits) lapply(fits,function(x) c(coef(x),se(x)))
                a <- pull(a)
                b <- pull(b)
            }
            stopifnot(isTRUE(all.equal(a,b,tolerance=1e-10,check.attributes=FALSE)))
        }
    }
    env
}

trade_fit <- function(e) {
    a <- e$adh
    mats <- c(list(cbind(e$W0,a$l_shind_manuf_cbp),e$W0),e$W)
    fit <- function(w) {
        q <- qr(e$sw*w)
        stopifnot(q$rank==ncol(w))
        r <- function(z) qr.resid(q,e$sw*z)
        z <- r(a$B)
        x <- r(a$shock)
        y <- r(a$d_sh_empl_mfg)
        b <- sum(z*y)/sum(z*x)
        sc <- rowsum(z*(y-b*x),a$statefip)
        G <- nrow(sc)
        n <- length(z)
        adj <- G/(G-1)*(n-1)/(n-q$rank-1)
        c(b=b,se=sqrt(adj*sum(sc^2))/abs(sum(z*x)))
    }
    vals <- t(vapply(mats,fit,numeric(2)))
    ref <- t(vapply(e$fits,function(f) unname(c(coef(f)[1],se(f)[1])),numeric(2)))
    rownames(vals) <- c("ADH","Omit share","Period","Sector by period")
    list(vals=vals,error=apply(abs(vals-ref),2,max))
}

trade_stats <- function(e,j) {
    a <- e$adh
    g <- e$shk$g
    perm <- as.matrix(e$perms[[j]])
    block <- if (j==1) e$shk$year else e$sector
    W <- e$W[[j]]
    H <- Matrix::sparseMatrix(i=e$tr$row,j=e$tr$col,x=e$tr$share,
                              dims=c(nrow(a),length(g)))
    stopifnot(ncol(perm)==1999L,nrow(perm)==length(g),
        all(apply(perm,2,function(p) all(sort(p)==seq_along(g)) && all(block[p]==block))),
        max(abs(as.numeric(H%*%g)-a$B))<1e-11)
    mu <- as.numeric(H%*%ave(g,block,FUN=mean))
    q <- qr(e$sw*W)
    res <- function(z) qr.resid(q,e$sw*z)
    stopifnot(max(abs(res(mu)))<1e-11)
    x <- res(a$shock)
    y <- res(a$d_sh_empl_mfg)
    # Evaluate all instruments by sparse multiplication, in batches.
    calc <- function(idx) {
        B <- as.matrix(H%*%matrix(g[P[,idx]],nrow=length(g)))
        z <- res(B)
        cbind(A=colSums(z*y),C=colSums(z*x),V=colSums(z*z))
    }
    P <- cbind(seq_along(g),perm)
    ix <- split(seq_len(ncol(P)),ceiling(seq_len(ncol(P))/100))
    m <- do.call(rbind,parallel::mclapply(ix,calc,mc.cores=4))
    stopifnot(min(m[,"V"])>0)
    p <- vapply(e$b_grid,function(b) {
        score <- abs(m[,"A"]-b*m[,"C"])/m[,"V"]
        mean(score>=score[1])
    },numeric(1))
    ok <- which(p>.05)
    stopifnot(max(abs(e$ri[,j]-c(range(e$b_grid[ok]),1+sum(diff(ok)>1),p[e$b_grid==0])))<1e-12)
    list(m=m,p=p,blocks=length(unique(block)))
}

# Regard each stored double cross product as an exact binary rational.
# Confirm the two order statistics by strict and inclusive counts.
trade_interval <- function(obj,grid) {
    m <- obj$m
    q <- gmp::as.bigq
    A <- q(m[,"A"])/q(m[,"V"])
    C <- q(m[,"C"])/q(m[,"V"])
    a <- A[1]
    c0 <- C[1]
    f <- A[-1]
    h <- C[-1]
    stopifnot(length(f)==1999,all(abs(h)<c0))
    t <- (a-f)/(c0-h)
    u <- (a+f)/(c0+h)
    l <- t
    r <- u
    flip <- t>u
    l[flip] <- u[flip]
    r[flip] <- t[flip]
    L <- l[order(as.numeric(l))[100]]
    R <- r[order(as.numeric(r),decreasing=TRUE)[100]]
    b <- a/c0
    stopifnot(sum(l<L)<100,sum(l<=L)>=100,sum(r>R)<100,sum(r>=R)>=100,
              all(l<=b),all(b<=r))
    v <- q(round(1000*grid),1000)
    stopifnot(all((L<=v & v<=R)==(obj$p>.05)))
    # Check every tail count, including rejected points.
    ld <- as.numeric(l)
    rd <- as.numeric(r)
    p <- vapply(grid,function(x)
        (1+sum(ld<=x & rd>=x))/2000,numeric(1))
    stopifnot(all(p==obj$p))
    c(observed=as.numeric(c0),largest=max(abs(as.numeric(h))),estimate=as.numeric(b),
      low=as.numeric(L),high=as.numeric(R),p0=(1+sum(abs(f)>=abs(a)))/2000)
}

# H maps treatment at a source school to pupil exposure at each destination.
school_data <- function(e) {
    a <- e$schools
    dist2 <- outer(a$east,a$east,"-")^2 + outer(a$north,a$north,"-")^2
    near <- 1*(dist2<9)
    diag(near) <- 0
    H <- sweep(near,2,a$pupils/1000,"*")
    N <- rowSums(H)
    D <- t(e$treat)
    stopifnot(all(a$id==seq_len(nrow(a))),all(near==e$near),all(D %in% 0:1),
              nrow(D)==75,ncol(D)==1000,all(colSums(D)==25),
              max(abs(N-e$N),abs(N/3-e$mu))<1e-12)
    X <- H%*%D
    Y <- .05*D + .03*X - .02*N + a$eta
    list(D=D,H=H,N=N,X=X,Y=Y)
}

school_fits <- function(s,e) {
    one <- function(j) {
        d <- s$D[,j]
        x <- s$X[,j]
        y <- s$Y[,j]
        N <- s$N
        fit <- function(z,C) {
            Q <- qr(C)
            a <- qr.resid(Q,z)
            den <- sum(a^2)
            stopifnot(Q$rank==ncol(C),den>0)
            b <- sum(a*y)/den
            u <- qr.resid(Q,y-b*z)
            n <- length(z)
            se <- sqrt(n/(n-Q$rank-1)*sum((u*a)^2))/den
            c(est=b,se=se)
        }
        C <- cbind(1,d)
        raw <- fit(x,C)
        rc <- fit(x-N/3,C)
        full <- fit(x,cbind(C,N))
        both <- fit(x-N/3,cbind(C,N))
        stopifnot(max(abs(full-both))<1e-12)
        cbind(Raw=raw,Recentered=rc,Controlled=full)
    }
    out <- simplify2array(parallel::mclapply(seq_len(ncol(s$D)),one,mc.cores=4))
    err <- apply(abs(out-e$dw),1,max)
    stopifnot(max(err)<1e-10)
    b <- out[1,,]
    se <- out[2,,]
    list(error=err,table=cbind(mean=rowMeans(b),sd=apply(b,1,sd),se=rowMeans(se),
              coverage=rowMeans(abs(b-.03)<=1.96*se)))
}

school_cov <- function(s,e) {
    H <- s$H
    n <- nrow(H)
    V <- (2/9)*(n*diag(n)-1)/(n-1)
    stopifnot(max(abs(colSums(V)))<1e-13,
        max(abs(diag(H%*%V)+(2/9)*s$N/(n-1)))<1e-12)
    # Scores for the sharp pair. The adjusted outcome is fixed across draws.
    u <- qr.resid(qr(cbind(1,s$N)),e$schools$eta)
    L <- cbind(Direct=u,Spillover=drop(crossprod(H,u)))
    exact <- crossprod(L,V%*%L)
    scores <- crossprod(s$D-1/3,L)
    stopifnot(max(abs(scores[,2]-as.numeric(crossprod(s$X-s$N/3,u))))<1e-10)
    list(V=V,exact=exact,empirical=cov(scores),
         exposure=H%*%V%*%t(H),scores=scores)
}

# Each observed row gets independent redraws from its own conditional design.
school_tests <- function(s,z,B=999L,seed=160750L) {
    n <- nrow(s$H)
    F <- seq.int(1L,n,by=3L)
    R <- setdiff(seq_len(n),F)
    q <- qr(cbind(1,s$N))
    rand <- function(d) {
        m <- length(d)
        ix <- replicate(B,sample.int(m))
        cbind(d,matrix(d[ix],m,B))
    }
    rank_p <- function(t) mean(t>=t[1])
    one <- function(j) {
        set.seed(seed+j,kind="Mersenne-Twister",sample.kind="Rejection")
        d <- s$D[,j]
        x <- s$X[,j]
        y <- s$Y[,j]
        draws <- rand(d)-1/3
        direct <- function(a,b,truth=FALSE) {
            u <- qr.resid(q,y-a*d-b*x)
            L <- cbind(u,drop(crossprod(s$H,u)))
            Sigma <- crossprod(L,z$V%*%L)
            S <- crossprod(draws,L)
            if (truth) stopifnot(max(abs(S[1,]-z$scores[j,]),abs(Sigma-z$exact))<1e-12)
            # A fixed zero statistic is valid on singular adjusted designs.
            if (rcond(Sigma)<1e-12) return(1)
            rank_p(rowSums((S%*%solve(Sigma))*S))
        }
        # Hold every focal label fixed. Exposure from other focal schools
        # cancels from the centered score, but remains in observed x.
        free <- rand(d[R])-mean(d[R])
        qF <- qr(cbind(1,s$N[F],d[F]))
        focal <- function(b) {
            u <- qr.resid(qF,y[F]-b*x[F])
            load <- drop(crossprod(s$H[F,R],u))
            rank_p(abs(drop(crossprod(free,load))))
        }
        c(joint_true=direct(.05,.03,TRUE),joint_zero=direct(0,0),
          focal_true=focal(.03),focal_zero=focal(0))
    }
    out <- vapply(parallel::mclapply(seq_len(ncol(s$D)),one,mc.cores=4,mc.set.seed=FALSE),
                  identity,numeric(4))
    stopifnot(all(out>=1/(B+1)),all(out<=1))
    cbind(first=out[,1],rejection=rowMeans(out<=.05))
}

# Report how much of each expected instrument the actual controls leave.
trade_controls <- function(e) {
    a <- e$adh
    g <- e$shk$g
    block <- e$shk$year
    H <- Matrix::sparseMatrix(i=e$tr$row,j=e$tr$col,x=e$tr$share,
                              dims=c(nrow(a),length(g)))
    mu <- cbind(period=as.numeric(H%*%ave(g,block,FUN=mean)),sector=a$mu2)
    stopifnot(max(abs(mu[,1]-a$S*tapply(g,block,mean)[1+a$t2]))<1e-10)
    mats <- c(list(e$W0,cbind(e$W0,a$l_shind_manuf_cbp),cbind(e$W0,a$S)),e$W,
              list(cbind(e$W[[1]],a$mu2)))
    calc <- function(w) {
        r <- function(v) qr.resid(qr(e$sw*w),e$sw*v)
        c(colSums(r(mu)^2),slope=sum(r(a$B)*r(a$d_sh_empl_mfg))/sum(r(a$B)*r(a$shock)))
    }
    m <- t(vapply(mats,calc,numeric(3)))
    m[,1:2] <- sweep(m[,1:2],2,m[1,1:2],"/")
    rownames(m) <- c("Base","ADH","Shared slope on S","Period","Sector by period","Both")
    stopifnot(max(m[4,1],m[5,2],m[6,1:2])<1e-20)
    m
}
