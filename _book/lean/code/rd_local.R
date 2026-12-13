# Chapter 14, Equations 9 to 11. Read the same data and code as the book.
rd_book <- function(book = "~/projects/books/causal_econometrics_guide") {
    library(rdrobust)
    library(fixest)
    library(dplyr)
    setFixest_nthreads(1)
    src <- readLines(file.path(book,"iv-rdd.qmd"),warn=FALSE)
    e <- new.env(parent=globalenv())
    data("rdrobust_RDsenate",package="rdrobust",envir=e)
    grDevices::pdf(NULL)
    on.exit(grDevices::dev.off())
    for (j in 1:7) {
        a <- which(startsWith(src,paste0("```{r rdd",j,",")))
        stopifnot(length(a)==1L)
        b <- min(which(seq_along(src)>a & src=="```"))
        invisible(capture.output(eval(parse(text=src[(a+1):(b-1)]),envir=e)))
        if (j==5) e$wide <- e$m
        if (j %in% c(3,4,6,7)) {
            key <- c("rdd_gpa","rdd_house","m","fs")[match(j,c(3,4,6,7))]
            file <- Sys.glob(file.path(path.expand(book),"iv-rdd_cache/html",paste0("rdd",j,"_*.rdb")))
            stopifnot(length(file)==1L)
            cache <- new.env()
            lazyLoad(sub("[.]rdb$","",file),envir=cache)
            for (k in c("Estimate","bws","ci","N_h","N_b"))
                stopifnot(isTRUE(all.equal(e[[key]][[k]],cache[[key]][[k]],tolerance=1e-7)))
        }
    }
    e
}

# Select all ties at the third-nearest distance on the same side.
rd_neighbors <- function(x) {
    groups <- split(seq_along(x),match(x,unique(x)))
    if (min(lengths(groups)) >= 4L) {
        return(function(y) {
            means <- rowsum(y,match(x,unique(x)),reorder=FALSE)/lengths(groups)
            g <- match(x,unique(x))
            (y-means[g,,drop=FALSE])*sqrt(lengths(groups)[g]/(lengths(groups)[g]-1))
        })
    }
    nn <- lapply(seq_along(x),function(i) {
        d <- abs(x-x[i])
        d[i] <- Inf
        which(d <= sort(d,partial=3)[3])
    })
    function(y) {
        out <- y
        for (i in seq_along(x)) {
            j <- nn[[i]]
            out[i,] <- sqrt(length(j)/(length(j)+1))*(y[i,]-colMeans(y[j,,drop=FALSE]))
        }
        out
    }
}

# The common factor 1/h matters for the pooled covariate regression.
rd_side <- function(x,h,b) {
    k <- pmax(0,1-abs(x)/h)/h
    g <- pmax(0,1-abs(x)/b)/b
    A <- cbind(1,x)
    B <- cbind(A,x^2)
    rows <- function(D,w) solve(crossprod(D,w*D),t(w*D))
    H <- rows(A,k)
    Q <- rows(B,g)
    a <- H[1,]
    curvature <- sum(a*x^2)
    r <- a-curvature*Q[3,]
    stopifnot(max(abs(drop(a%*%A)-c(1,0)))<1e-8,
              max(abs(drop(r%*%B)-c(1,0,0)))<1e-8)
    list(k=k, a=a, r=r, curvature=curvature,
         residual=function(y) y-A%*%(H%*%y), nn=rd_neighbors(x))
}

rd_rebuild <- function(x,y,fit,treatment=NULL,controls=NULL) {
    x <- x-fit$c
    i <- which(complete.cases(x,y))
    x <- x[i]
    d <- cbind(y=y,treatment,controls)[i,,drop=FALSE]
    z <- 1L+as.integer(x>=0)
    h <- fit$bws[1,]
    b <- fit$bws[2,]
    keep <- which(abs(x)<pmax(h[z],b[z]))
    x <- x[keep]
    z <- z[keep]
    d <- d[keep,,drop=FALSE]
    stopifnot(!any(x==0),fit$p==1,fit$q==2,
              all(table(z[abs(x)<h[z]])==fit$N_h),
              all(table(z[abs(x)<b[z]])==fit$N_b))
    sides <- lapply(1:2,function(j) rd_side(x[z==j],h[j],b[j]))
    R <- d
    k <- a <- r <- numeric(length(z))
    for (j in 1:2) {
        s <- sides[[j]]
        ii <- z==j
        sign <- 2*j-3
        a[ii] <- sign*s$a
        r[ii] <- sign*s$r
        k[ii] <- s$k
        R[ii,] <- s$residual(d[ii,,drop=FALSE])
    }
    response <- seq_len(1L+as.integer(!is.null(treatment)))
    Y <- d[,response,drop=FALSE]
    if (!is.null(controls)) {
        Z <- R[,-response,drop=FALSE]
        gamma <- qr.solve(Z*sqrt(k),R[,response,drop=FALSE]*sqrt(k))
        Y <- Y-d[,-response,drop=FALSE]%*%gamma
        stopifnot(max(abs(gamma[order(nchar(colnames(controls))),,drop=FALSE]-fit$coef_covs))<1e-6)
    }
    E <- Y
    for (j in 1:2) E[z==j,] <- sides[[j]]$nn(Y[z==j,,drop=FALSE])
    raw <- as.vector(a%*%Y)
    bc <- as.vector(r%*%Y)
    V <- crossprod(a*E)
    B <- crossprod(r*E)
    if (is.null(treatment)) {
        est <- c(raw,bc,sqrt(V),sqrt(B))
    } else {
        grad <- c(1/raw[2],-raw[1]/raw[2]^2)
        slope <- raw[1]/raw[2]
        est <- c(slope,slope+sum(grad*(bc-raw)),
                 sqrt(t(grad)%*%V%*%grad),sqrt(t(grad)%*%B%*%grad))
    }
    stopifnot(max(abs(est-as.vector(fit$Estimate)))<1e-6)
    ci <- est[2]+c(-1,1)*qnorm(.975)*est[4]
    stopifnot(max(abs(ci-fit$ci[3,]))<1e-6)
    list(est=est,ci=ci,x=x,a=a,r=r,V=V,B=B,raw=raw,bc=bc,
         info=c(left=fit$N_h[1],right=fit$N_h[2],pilot=sum(fit$N_b),
                outside=sum(abs(x)>=h[z] & r!=0),sumabs=sum(abs(r))))
}

rd_all <- function(e) {
    S <- e$rdrobust_RDsenate
    d <- e$vet
    list(GPA=rd_rebuild(e$GPA,e$future_success,e$rdd_gpa),
         Senate=rd_rebuild(S$margin,S$vote,e$rdd_house),
         Mortgages=rd_rebuild(d$qob_minus_kw,d$home_ownership,e$m,d$vet_wwko,e$conmatrix),
         Stage=rd_rebuild(d$qob_minus_kw,d$vet_wwko,e$fs,controls=e$conmatrix))
}

rd_invert <- function(y,V,z=qnorm(.975)) {
    H <- tcrossprod(y)-z^2*V
    c(A=H[2,2],B=H[1,2],C=H[1,1],AC_minus_B2=det(H),
      all_real=H[2,2]<0 && det(H)>=0)
}

rd_rank <- function(d) {
    x <- sort(unique(d$qob_minus_kw))
    n <- x-.5
    q <- d$qob[match(x,d$qob_minus_kw)]
    stopifnot(all(q==1+(n+3)%%4))
    above <- as.numeric(x>0)
    Z <- model.matrix(~ x*above + factor(q))
    mask <- abs(x)<4
    stopifnot(all(above[mask]==((x+2.5)/4-c(0,.25,.5,-.25)[q])[mask]))
    t(vapply(c(2,3,4,5,12),function(k) {
        W <- Z[abs(x)<k,,drop=FALSE]
        c(per_side=k,columns=ncol(W),rank=qr(W)$rank,
          without_jump=qr(W[,colnames(W)!="above"])$rank)
    },numeric(4)))
}

# Keep the GPA design and draw fresh errors. The two fits use the same draws.
rd_sim <- function(e,g,per_worker=500L) {
    x <- e$GPA
    mu <- 10+1.5*x+2*(x>3)
    j <- which(abs(x-3)<e$rdd_gpa$bws[2,1])
    stopifnot(max(abs(x[j]-3-g$x))<1e-12)
    N <- matrix(0,length(j),length(j))
    for (side in list(g$x<0,g$x>0))
        N[side,side] <- rd_neighbors(g$x[side])(diag(sum(side)))
    s <- sqrt(sum(g$r^2))
    z <- qnorm(.975)
    one <- function(k) {
        set.seed(14090L+k)
        Y <- mu+matrix(rnorm(length(x)*per_worker),nrow=length(x))
        y <- Y[j,]
        center <- drop(g$r%*%y)
        E <- N%*%y
        naive <- sqrt(colSums((g$a*E)^2))
        robust <- sqrt(colSums((g$r*E)^2))
        auto <- t(apply(Y,2,function(u) {
            f <- rdrobust::rdrobust(u,x,c=3)
            c(adaptive=f$Estimate[2],se=f$Estimate[4],h=f$bws[1,1],b=f$bws[2,1])
        }))
        cbind(center,naive,robust,auto)
    }
    runs <- parallel::mclapply(1:4,one,mc.cores=4,mc.set.seed=FALSE)
    stopifnot(all(vapply(runs,is.matrix,TRUE)))
    a <- as.data.frame(do.call(rbind,runs))
    tab <- function(t,se) {
        pass <- abs(t-2)<=z*se
        c(mean=mean(t),sd=sd(t),mean_se=mean(se),coverage=mean(pass),
          mcse=sd(pass)/sqrt(length(pass)))
    }
    list(n=nrow(a),s=s,expected_nn=s^2+sum((g$r*drop(N%*%mu[j]))^2),
         simulated_nn=mean(a$robust^2),
         comparison=with(a,rbind(known=tab(center,s),uncorrected_se=tab(center,naive),
                       corrected_se=tab(center,robust),reselected=tab(adaptive,se))),
         bandwidths=summary(a[,c("h","b")]))
}
