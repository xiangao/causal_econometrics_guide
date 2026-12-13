# Chapter 17. Ratio moments and score inversion, R book 9068c14.
# Source terza_profile.R first to read the book panel.

count_examples <- function() {
    z <- rep(0:1,each=4)
    d <- c(0,0,0,1,0,1,1,1)
    bad <- c(0,0,0,1,4,1,1,1)
    weak <- c(1,1,1,3,3,1,1,1)
    stopifnot(all(tapply(bad,d,mean)==1),mean(z*(bad-1))==3/8)
    err <- max(vapply(seq(-10,10,by=.1),function(a) {
        b <- log(3*(1+exp(-a))/4)
        max(abs(tapply(weak*exp(-b-a*d),z,mean)-1))
    },numeric(1)))
    stopifnot(err<1e-12)
    c(excluded=mean(z*(bad-1)),weak_error=err,
      lagged=mean(1-c(0,2)),current=mean(c(0,1)*(1-c(0,2))),
      weighted=mean(c(1,2)*(1-c(0,2))))
}

count_parts <- function(d,b=.4,y=d$y1) {
    w <- cbind(Z=d$z-ave(d$z,d$id),X=d$x-ave(d$x,d$id))
    R <- y*exp(-b*d$x)
    part <- function(treated) rowsum(w*(R*(d$y2==treated)),d$id)
    list(A=part(0),B=part(1))
}

count_oracle <- function(d) {
    # Conditional expectation of each contribution given design and unit
    # effect, integrating out the treatment shock and the count.
    scale <- exp(.5+d$alpha+.2^2/2)
    prob <- pnorm(d$latent+.2)
    w <- cbind(Z=d$z-ave(d$z,d$id),X=d$x-ave(d$x,d$id))
    list(A=rowsum(w*(scale*(1-prob)),d$id),
         B=rowsum(w*(scale*exp(.8)*prob),d$id))
}

count_root <- function(o,weights=c(1,1)) {
    a <- colMeans(o$A)
    b <- colMeans(o$B)
    m <- sum(weights*b^2)
    k <- sum(weights*a*b)
    if (m==0) return(list(status="flat"))
    if (k>=0) return(list(status="boundary"))
    q <- -k/m
    g <- o$A+q*o$B
    infl <- drop(g%*%(weights*b))/(q*m)
    c(slope=-log(q),se=sd(infl)/sqrt(nrow(g)),loss=sum(weights*colMeans(g)^2),
      mass=m,derivative=-2*q*sum(weights*b*colMeans(g)))
}

# Invert the scalar score inequality on q > 0. Return every connected
# component in slope units. A singleton can occur at a repeated root.
count_set <- function(A,B,z=qnorm(.975)) {
    n <- length(A)
    stopifnot(n==length(B),n>1)
    k <- z^2/n
    a <- mean(B)^2-k*var(B)
    b <- 2*(mean(A)*mean(B)-k*cov(A,B))
    c0 <- mean(A)^2-k*var(A)
    disc <- b^2-4*a*c0
    roots <- numeric()
    if (a==0 && b!=0) roots <- -c0/b
    if (a!=0 && disc==0) roots <- -b/(2*a)
    if (a!=0 && disc>0) {
        u <- -.5*(b+if (b<0) -sqrt(disc) else sqrt(disc))
        roots <- c(u/a,c0/u)
    }
    r <- sort(unique(roots[roots>0]))
    breaks <- c(0,r,Inf)
    lo <- head(breaks,-1)
    hi <- tail(breaks,-1)
    x <- ifelse(is.finite(hi),(lo+hi)/2,lo+max(1,tail(lo,1)))
    keep <- (a*x+b)*x+c0<=0
    out <- cbind(lo[keep],hi[keep])
    for (v in r) if (!any(out==v)) out <- rbind(out,c(v,v))
    if (nrow(out)==2 && out[1,2]==out[2,1]) out <- matrix(range(out),1,2)
    out <- -log(out[,2:1,drop=FALSE])
    colnames(out) <- c("lower","upper")
    out[order(out[,1]),,drop=FALSE]
}

count_check <- function(d,o) {
    R <- d$y1*exp(-.8*d$y2-.4*d$x)
    n <- length(unique(d$id))
    ids <- split(seq_len(nrow(d)),d$id)
    pairs <- function(w) vapply(ids,function(j)
        sum(w[j]*outer(R[j],R[j],"-"))/length(j),numeric(1))
    g <- o$A+exp(-.8)*o$B
    err <- max(abs(cbind(pairs(d$z),pairs(d$x))-g))
    stopifnot(n==500,nrow(g)==n,err<1e-10)
    ci <- count_set(o$A[,1],o$B[,1])
    for (t in seq(-5,5,by=.01)) {
        v <- o$A[,1]+exp(-t)*o$B[,1]
        stopifnot((abs(mean(v))<=qnorm(.975)*sd(v)/sqrt(n))==
                  any(ci[,1]<=t & t<=ci[,2]))
    }
    stopifnot(count_root(list(A=matrix(1),B=matrix(0)),1)$status=="flat",
              count_root(list(A=matrix(1),B=matrix(1)),1)$status=="boundary")
    list(pair_error=err,ci=ci)
}

count_gap <- function(d) {
    j <- which(d$time>1)
    s <- j-1
    stopifnot(all(d$id[j]==d$id[s]))
    x <- .8*d$y2+.4*d$x
    R <- d$y1*exp(-x)
    scale <- exp(.5+d$alpha[s]+.02)
    bias <- scale*exp(.4*d$x[s])*expm1(.8)*(pnorm(d$latent[s])-pnorm(d$latent[s]+.2))
    stopifnot(all(bias<0))
    # Integrate the earlier error directly, splitting at the threshold.
    one <- function(i) {
        f <- function(v) dnorm(v)-dnorm(v,mean=.2)
        m <- -d$latent[s[i]]
        scale[i]*exp(.4*d$x[s[i]])*(integrate(f,-Inf,m,rel.tol=1e-11)$value+
                     exp(.8)*integrate(f,m,Inf,rel.tol=1e-11)$value)
    }
    check <- unique(round(seq(1,length(s),length.out=100)))
    err <- max(abs(vapply(check,one,numeric(1))-bias[check]))
    stopifnot(err<1e-9)
    c(ratio=mean(R[j]-R[s]),quasi=mean(exp(x[s])*(R[j]-R[s])),
      conditional=mean(bias),integration_error=err)
}

# Jointly estimate the treatment and X slopes with two moments. Profile
# the determinant, then verify both original equations and the derivative.
count_joint <- function(d) {
    w <- cbind(Z=d$z-ave(d$z,d$id),X=d$x-ave(d$x,d$id))
    n <- length(unique(d$id))
    pair <- function(v) cbind(drop(crossprod(w,v*(1-d$y2))),
                              drop(crossprod(w,v*d$y2)))/n
    jac <- function(a,b) {
        v <- d$y1*exp(-a*d$y2-b*d$x)
        -crossprod(w,v*cbind(d$y2,d$x))/n
    }
    f <- function(b) det(pair(d$y1*exp(-b*d$x)))
    b <- uniroot(f,c(-2,2),tol=1e-13)$root
    p <- pair(d$y1*exp(-b*d$x))
    q <- unname(-p[1,1]/p[1,2])
    stopifnot(q>0)
    a <- -log(q)
    r <- d$y1*exp(-a*d$y2-b*d$x)
    g <- rowsum(w*r,d$id)
    J <- jac(a,b)
    L <- solve(J)
    v <- L%*%cov(g)%*%t(L)/n
    err <- max(abs(colMeans(g)))
    stopifnot(err<1e-9)
    # Independent Newton solve on the two moments.
    theta <- c(0,0)
    X <- cbind(d$y2,d$x)
    for (i in 1:30) {
        R <- d$y1*exp(-drop(X%*%theta))
        step <- drop(solve(crossprod(w,R*X),crossprod(w,R)))
        theta <- theta+step
        if (max(abs(step))<1e-11) break
    }
    stopifnot(max(abs(theta-c(a,b)))<1e-9)
    # For every b in a cell, bound changes in the two columns and their
    # derivatives by the sum of absolute contributions times expm1.
    # Verify strict monotonicity of the determinant on the search range.
    lower <- function(mid,h) {
        R <- d$y1*exp(-mid*d$x)
        D <- -d$x*R
        eps <- expm1(h*abs(d$x))
        delta <- function(v) crossprod(abs(w),(abs(v)*eps)*cbind(1-d$y2,d$y2))/n
        e <- delta(R)
        de <- delta(D)
        p <- pair(R)
        dp <- pair(D)
        u <- abs(dp[,1])*rev(e[,2])+de[,1]*rev(abs(p[,2])+e[,2])
        v <- abs(p[,1])*rev(de[,2])+e[,1]*rev(abs(dp[,2])+de[,2])
        det(cbind(dp[,1],p[,2]))+det(cbind(p[,1],dp[,2]))-sum(u+v)
    }
    cells <- function(mid,h) {
        lb <- lower(mid,h)
        if (lb>0) return(lb)
        if (h<1e-6) stop("Derivative bound inconclusive")
        c(cells(mid-h/2,h/2),cells(mid+h/2,h/2))
    }
    bounds <- cells(0,2)
    c(alpha=a,x=b,se_alpha=sqrt(v[1,1]),se_x=sqrt(v[2,2]),moment=err,
      newton=max(abs(theta-c(a,b))),cells=length(bounds),lower=min(bounds))
}

# Independent rows. Both designs have the same treatment rule.
count_sim <- function(B=2000L,n=500L,workers=4L) {
    one <- function(k) {
        set.seed(170000+k)
        i <- sample.int(8,n,replace=TRUE)
        z <- as.numeric(i>4)
        d <- c(0,0,0,1,0,1,1,1)[i]
        w <- 2*z-1
        run <- function(y) {
            A <- w*y*(1-d)
            B <- w*y*d
            ci <- count_set(A,B)
            for (t in c(-2,0,2)) {
                v <- A+exp(-t)*B
                stopifnot(any(ci[,1]<=t & ci[,2]>=t)==
                    (abs(mean(v))<=qnorm(.975)*sd(v)/sqrt(n)))
            }
            q <- -sum(A)/sum(B)
            c(cover=any(ci[,1]<=0 & ci[,2]>=0),
              bounded=nrow(ci)>0 && all(is.finite(ci)),
              finite=is.finite(q) && q>0,
              uninformative=nrow(ci)==1 && all(is.infinite(ci)))
        }
        rbind(Strong=run(c(1,2,1,2,1,2,1,2)[i]),
              Weak=run(c(1,1,1,3,3,1,1,1)[i]))
    }
    draws <- parallel::mclapply(seq_len(B),one,mc.cores=workers,mc.set.seed=FALSE)
    stopifnot(all(vapply(draws,is.matrix,logical(1))))
    Reduce("+",draws)/B
}
