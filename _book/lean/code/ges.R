# A row of the coefficient matrix indexes the parent.
ges_inputs <- function() {
    suppressPackageStartupMessages(library(pcalg))
    set.seed(2025)
    g <- randomDAG(8,prob=.35,lB=.25,uB=1)
    graph::nodes(g) <- paste0("X",1:8)
    x <- rmvDAG(2000,g,errDist="normal")
    colnames(x) <- graph::nodes(g)
    D <- as(g,"matrix")
    pop <- crossprod(solve(diag(8)-D))
    list(g=g,truth=D!=0,pop=pop,x=x,emp=cov(x))
}

# Check both orientations against the local scores actually used in R.
ges_queries <- function(d) {
    V <- seq_len(ncol(d$x))
    labs <- colnames(d$x)
    pairs <- combn(V,2,simplify=FALSE)
    n <- nrow(d$x)
    score <- new("GaussL0penObsScore",d$x)
    part <- function(S,U) {
        K <- solve(S[U,U])
        -K[1,2]/sqrt(K[1,1]*K[2,2])
    }
    gain <- function(i,j,P) {
        score$local.score(j,c(i,P))-score$local.score(j,P)
    }
    tab <- parallel::mclapply(pairs,function(ij) {
        i <- ij[1]; j <- ij[2]
        other <- setdiff(V,ij)
        do.call(rbind,lapply(0:(2^length(other)-1),function(mask) {
            P <- other[as.logical(intToBits(mask)[seq_along(other)])]
            c(i=i,j=j,mask=mask,null=as.numeric(pcalg::dsep(labs[i],labs[j],labs[P],d$g)),
              rho=unname(part(d$pop,c(ij,P))),r=unname(part(d$emp,c(ij,P))),
              forward=gain(i,j,P),reverse=gain(j,i,P))
        }))
    },mc.cores=4L,mc.set.seed=FALSE)
    z <- as.data.frame(do.call(rbind,tab))
    z$null <- z$null==1
    z$change <- -(n*log1p(-z$r^2)+log(n))/2
    z$error <- pmax(abs(z$change-z$forward),abs(z$change-z$reverse))
    stopifnot(nrow(z)==1792L,all(z$null==(abs(z$rho)<1e-10)),max(z$error)<1e-8)
    z
}

# Enumerate all DAGs in this class by reversing covered arrows.
ges_reps <- function(A) {
    key <- function(B) paste0(as.integer(B),collapse="")
    seen <- key(A)
    queue <- list(A)
    k <- 1L
    while (k<=length(queue)) {
        B <- queue[[k]]
        k <- k+1L
        for (j in seq_len(ncol(B))) for (i in which(B[,j])) {
            pa <- B[,j]
            pa[i] <- FALSE
            if (!all(pa==B[,i])) next
            C <- B
            C[i,j] <- FALSE
            C[j,i] <- TRUE
            id <- key(C)
            if (id %in% seen) next
            seen <- c(seen,id)
            queue[[length(queue)+1L]] <- C
        }
    }
    queue
}

# Precompute residual log variances from the covariance matrix.
ges_local <- function(S,n) {
    p <- ncol(S)
    V <- seq_len(p)
    bits <- 2^(V-1L)
    L <- matrix(NA_real_,2^p,p)
    for (mask in 0:(2^p-1)) {
        P <- which(bitwAnd(mask,bits)!=0L)
        J <- setdiff(V,P)
        if (!length(J)) next
        R <- S[J,J,drop=FALSE]
        if (length(P)) R <- R-S[J,P,drop=FALSE] %*%
            solve(S[P,P,drop=FALSE],S[P,J,drop=FALSE])
        L[mask+1L,J] <- -(n*log(diag(R))+length(P)*log(n))/2
    }
    L
}

# Enumerate all legal single-edge moves, including those requiring
# a change of representative. Stop each phase at zero improvement.
ges_path <- function(S,n,truth) {
    p <- ncol(S)
    V <- seq_len(p)
    L <- ges_local(S,n)
    bits <- 2^(V-1L)
    A <- matrix(FALSE,p,p)
    states <- list()
    for (up in c(TRUE,FALSE)) repeat {
        reps <- ges_reps(A)
        best <- 0
        nextA <- A
        for (B in reps) {
            if (up) {
                reach <- B
                for (k in V) reach <- reach | outer(reach[,k],reach[k,],"&")
                eligible <- !B & !t(reach)
                diag(eligible) <- FALSE
            } else eligible <- B
            for (j in V) {
                old <- 1+sum(bits[B[,j]])
                for (i in which(eligible[,j])) {
                    new <- old+if (up) bits[i] else -bits[i]
                    gain <- L[new,j]-L[old,j]
                    if (gain>best) {
                        best <- gain
                        nextA <- B
                        nextA[i,j] <- up
                    }
                }
            }
        }
        states[[length(states)+1L]] <- c(up=up,edges=sum(A),reps=length(reps),gain=best)
        if (best==0) break
        A <- nextA
    }
    list(A=A,states=as.data.frame(do.call(rbind,states)),
         correct=any(vapply(reps,function(B) all(B==truth),logical(1))))
}

ges_compare <- function(d,z) {
    # With fixed population moments and n>=3 the cutoff decreases.
    a <- -log1p(-min(abs(z$rho[!z$null]))^2)
    boundary <- function(n) log(n)/n-a
    hi <- 4
    while (boundary(hi)>=0) hi <- 2*hi
    first <- floor(uniroot(boundary,c(3,hi),tol=1e-8)$root)+1
    stopifnot(boundary(first-1)>=0,boundary(first)<0)
    sim <- rbind(data.frame(input="Sample",n=nrow(d$x)),
        data.frame(input="Population",n=c(nrow(d$x),1e4,1e5,1e6,first-1,first)))
    # Opposite pairs of Cholesky rows have zero mean. Scaling the penalty
    # by m/n gives scores proportional to the n-observation BIC up to constants.
    H <- chol(d$pop)
    seed <- sqrt(nrow(H))*rbind(H,-H)
    stopifnot(max(abs(crossprod(seed)/nrow(seed)-d$pop))<1e-12)
    do.call(rbind,lapply(seq_len(nrow(sim)),function(k) {
        n <- sim$n[k]
        pop <- sim$input[k]=="Population"
        X <- if (pop) seed else d$x
        S <- if (pop) d$pop else d$emp
        r <- if (pop) z$rho else z$r
        improve <- r^2 > -expm1(-log(n)/n)
        path <- ges_path(S,n,d$truth)
        score <- new("GaussL0penObsScore",X,lambda=nrow(X)*log(n)/(2*n))
        classic <- ges(score,phase=c("forward","backward"),iterate=FALSE)
        default <- ges(score)
        same <- function(B) any(vapply(ges_reps(path$A),function(A) all(A==B),logical(1)))
        stopifnot(same(as(classic$repr,"matrix")),same(as(default$repr,"matrix")))
        data.frame(sim[k,],missed=sum(!z$null & !improve),false=sum(z$null & improve),
            added=sum(path$states$up)-1,deleted=sum(!path$states$up)-1,
            recovered=path$correct)
    }))
}
