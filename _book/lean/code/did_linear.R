# Each column of Y is a calendar date. Stacking columns puts units
# inside dates. Zero in the source means never treated.
makePanel <- function(d) {
  d <- as.data.frame(d[order(d$t,d$id),])
  stopifnot(!anyNA(d[c("id","g","t","y","x")]),all(table(d$id,d$t)==1),
            all(diff(sort(unique(d$t)))==1))
  id <- unique(d$id)
  yr <- unique(d$t)
  n <- length(id)
  T <- length(yr)
  g <- d$g[seq_len(n)]
  x <- d$x[seq_len(n)]
  stopifnot(all(d$g==rep(g,T)),all(d$x==rep(x,T)),all(d$id==rep(id,T)),
            all(g==0 | (g>yr[1] & g<=max(yr))))
  list(d=d,n=n,T=T,yr=yr,g=g,x=x,Y=matrix(d$y,n))
}

# For an adopter's target mean m, these weights evaluate an affine
# least-squares regression on eligible observations at m.
predictWeights <- function(eligible,x,m) {
  z <- x[eligible]
  stopifnot(length(z)>0)
  w <- numeric(length(x))
  w[eligible] <- 1/length(z)
  if (any(z!=mean(z))) {
    w[eligible] <- w[eligible]+(m-mean(z))*(z-mean(z))/sum((z-mean(z))^2)
  }
  stopifnot(abs(sum(w)-1)<1e-10,abs(sum(w*x)-m)<1e-10)
  w
}

# Compare a treated cohort to its own reference dates. Remove the
# estimated change in untreated outcomes. Return a full observation
# weight vector for each cell, in the same order as the input panel.
contrastWeights <- function(p,cg,adjust) {
  x <- if (adjust) p$x else numeric(p$n)
  Y <- p$Y
  g <- p$g
  yr <- p$yr
  B <- expand.grid(c=sort(unique(g[g>0])),t=yr)
  cells <- B[if (cg=="never") B$t!=B$c-1 else B$t>=B$c,]
  W <- vapply(seq_len(nrow(cells)),function(k) {
    c <- cells$c[k]
    r <- match(c,yr)
    t <- match(cells$t[k],yr)
    m <- mean(x[g==c])
    target <- (g==c)/sum(g==c)
    delta <- function(t,base) {
      v <- numeric(p$T)
      v[t] <- 1
      v[base] <- -1/length(base)
      v
    }
    if (cg=="never") {
      w <- predictWeights(g==0,x,m)
      return(as.vector(outer(target-w,delta(t,r-1L))))
    }
    A <- outer(target,delta(t,seq_len(r-1L)))
    for (j in r:t) {
      w <- predictWeights(g==0 | g>yr[j],x,m)
      scale <- if (j==t) 1 else 1/j
      A <- A-scale*outer(w,delta(j,seq_len(j-1L)))
    }
    as.vector(A)
  },numeric(length(Y)))
  cells$event <- cells$t-cells$c
  cells$n <- vapply(cells$c,function(c) sum(g==c),numeric(1))
  list(W=W,cells=cells)
}

aggregateCells <- function(cells) {
  post <- cells$event>=0
  masks <- function(v,name) {
    k <- sort(unique(v[post]))
    M <- outer(v,k,"==") & post
    colnames(M) <- paste0(name,k)
    M
  }
  Z <- cbind(ATT=post,masks(cells$event,"e"),masks(cells$t,"t"))
  Z <- Z*cells$n
  sweep(Z,2,colSums(Z),"/")
}

linearFit <- function(p,cg,adjust) {
  d <- p$d
  z <- contrastWeights(p,cg,adjust)
  cells <- z$cells
  W <- z$W
  B <- model.matrix(~factor(g)+factor(t),d)
  J <- outer(d$g,cells$c,"==")*outer(d$t,cells$t,"==")
  colnames(J) <- paste(cells$c,cells$t,sep=".")
  X <- cbind(B,J)
  C <- rbind(matrix(0,ncol(B),ncol(J)),diag(ncol(J)))
  if (adjust) {
    X <- cbind(X,d$x*X)
    C <- rbind(C,sweep(C,2,drop(crossprod(J,d$x))/cells$n,"*"))
  }
  # Independent QR calculation with raw (uncentered) intercepts and slopes.
  qrFit <- lm.fit(X,d$y)
  stopifnot(qrFit$rank==ncol(X))
  direct <- X%*%solve(crossprod(X),C)
  err <- c(weights=max(abs(W-direct)),target=max(abs(crossprod(X,W)-C)),
           coefficients=max(abs(crossprod(W,d$y)-crossprod(C,qrFit$coefficients))),
           rows=max(abs(rowsum(W,d$id))),times=max(abs(rowsum(W,d$t))))
  stopifnot(max(err)<1e-8)
  # Every treated row has only its own cell's weights, including
  # negative-event rows that are saturated in the never specification.
  stopifnot(max(abs(W[rowSums(J)>0,,drop=FALSE]-
            sweep(J,2,cells$n,"/")[rowSums(J)>0,,drop=FALSE]))<1e-10)
  est <- drop(crossprod(W,d$y))
  M <- aggregateCells(cells)
  score <- rowsum(W*qrFit$residuals,d$id)
  ssc <- p$n/(p$n-1)*(nrow(d)-1)/(nrow(d)-qrFit$rank)
  cov <- crossprod(score%*%M)*ssc
  output <- data.frame(estimate=drop(crossprod(M,est)),se=sqrt(diag(cov)))
  list(cells=cbind(cells,estimate=est),agg=output,M=M,W=W,score=score,
       cov=cov,err=err,rank=qrFit$rank,ssc=ssc)
}

# Compare to the package design, predictions and reported uncertainty.
packageFit <- function(p,cg,adjust,z) {
  d <- p$d
  f <- if (adjust) y~x else y~1
  M <- etwfe::etwfe(f,tvar=t,gvar=g,data=d,vcov=~id,cgroup=cg)
  stopifnot(attr(vcov(M,attr=TRUE),"df.K")==z$rank)
  map <- paste0(".Dtreat:g::",z$cells$c,":t::",z$cells$t)
  est <- unname(coef(M)[map])
  K <- diag(length(coef(M)))[match(map,names(coef(M))),,drop=FALSE]
  V <- crossprod(z$M,K)%*%vcov(M)%*%crossprod(K,z$M)
  # Also run the margins calls used by the chapter, including the
  # actual event horizon and calendar-year groupings.
  margin <- function(how) {
    e <- as.data.frame(etwfe::emfx(M,type=how))
    if (how=="event") e <- e[e$event>=0,]
    key <- switch(how,simple="ATT",event=paste0("e",e$event),
                  calendar=paste0("t",e$t))
    stopifnot(all(key %in% rownames(z$agg)))
    c(max(abs(e$estimate-z$agg[key,1])),max(abs(e$std.error-z$agg[key,2])))
  }
  m <- vapply(c("simple","event","calendar"),margin,numeric(2))
  c(cell=max(abs(est-z$cells$estimate)),cov=max(abs(V-z$cov)),
    estimate=max(m[1,]),se=max(m[2,]))
}

# Move from the last pre-period to the full pre-period average, keeping
# the never-treated trend fixed. Then vary the comparison set by date.
comparisonGap <- function(p,pooled,anchored) {
  cells <- pooled$cells
  x <- p$x
  g <- p$g
  yr <- p$yr
  Y <- p$Y
  one <- function(i) {
    c <- cells$c[i]
    t <- cells$t[i]
    j <- match(c,yr)
    t1 <- match(t,yr)
    ref <- seq_len(j-1L)
    tr <- (g==c)/sum(g==c)
    m <- sum(tr*x)
    q <- predictWeights(g==0,x,m)
    gap <- drop(crossprod(tr-q,Y))
    baseline <- gap[j-1L]-mean(gap[ref])
    increments <- vapply(j:t1,function(r) {
      z <- predictWeights(g==0 | g>yr[r],x,m)
      sum((q-z)*(Y[,r]-rowMeans(Y[,seq_len(r-1L),drop=FALSE])))*
        if (r==t1) 1 else 1/r
    },numeric(1))
    a <- anchored$cells
    from <- a$estimate[a$t==t & a$c==c]
    stopifnot(length(from)==1L)
    c(never=from,baseline=baseline,pool=sum(increments),
      notyet=cells$estimate[i])
  }
  tab <- t(vapply(seq_len(nrow(cells)),one,numeric(4)))
  stopifnot(max(abs(tab[,1]+tab[,2]+tab[,3]-tab[,4]))<1e-10)
  tab
}

# The panel DR score subtracts an odds-weighted mean of the
# never-treated residuals from the regression-adjusted DiD.
drCells <- function(p,fit) {
  cells <- subset(fit$cells,event>=0)
  g <- p$g
  one <- function(i) {
    c <- cells$c[i]
    ids <- g==c | g==0
    D <- as.numeric(g[ids]==c)
    x <- p$x[ids]
    y1 <- p$Y[ids,match(cells$t[i],p$yr)]
    y0 <- p$Y[ids,match(c-1,p$yr)]
    delta <- y1-y0
    m <- lm.fit(cbind(1,x)[D==0,],delta[D==0])$coefficients
    e <- delta-drop(cbind(1,x)%*%m)
    propensity <- glm.fit(cbind(1,x),D,family=binomial())$fitted.values
    odds <- ifelse(D==0 & propensity<.995,propensity/(1-propensity),0)
    corr <- sum(odds*e)/sum(odds)
    raw <- mean(e[D==1])
    direct <- DRDID::drdid_panel(y1,y0,D,cbind(1,x))$ATT
    c(raw=raw,correction=corr,dr=raw-corr,package=direct)
  }
  tab <- t(vapply(seq_len(nrow(cells)),one,numeric(4)))
  stopifnot(max(abs(tab[,1]-cells$estimate))<1e-10)
  cbind(cells,tab)
}

# Project out the unit intercepts. Recompute the weights and residuals
# independently, using only within-unit variation.
unitCheck <- function(p,z,adjust) {
  d <- p$d
  cells <- z$cells
  B <- model.matrix(~factor(t),d)[,-1,drop=FALSE]
  J <- outer(d$g,cells$c,"==")*outer(d$t,cells$t,"==")
  X <- cbind(B,J)
  C <- rbind(matrix(0,ncol(B),ncol(J)),diag(ncol(J)))
  if (adjust) {
    X <- cbind(X,d$x*X)
    C <- rbind(C,sweep(C,2,drop(crossprod(J,d$x))/cells$n,"*"))
  }
  index <- rep(seq_len(p$n),p$T)
  withinUnit <- function(A) A-rowsum(A,index)[index,,drop=FALSE]/p$T
  X <- withinUnit(X)
  fe <- lm.fit(X,drop(withinUnit(as.matrix(d$y))))
  stopifnot(fe$rank==ncol(X))
  W <- X%*%solve(crossprod(X),C)
  score <- rowsum(W*fe$residuals,d$id)
  c(weight=max(abs(W-z$W)),cell=max(abs(crossprod(C,fe$coefficients)-cells$estimate)),
    score=max(abs(score-z$score)),cov=max(abs(crossprod(score%*%z$M)-z$cov/z$ssc)))
}
