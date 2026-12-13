# Balanced block adoption, no covariates. A positive mass in each group
# suffices. Individual weights may vanish.
regression_check <- function(Y, N0, T0, fit, unit = TRUE) {
  w <- attr(fit, "weights")
  n <- nrow(Y)
  periods <- ncol(Y)
  g <- as.numeric(seq_len(n) > N0)
  h <- as.numeric(seq_len(periods) > T0)
  W <- tcrossprod(g,h)
  omega <- c(w$omega,rep(1/(n-N0),n-N0))
  lambda <- if (unit) c(w$lambda,rep(1/(periods-T0),periods-T0)) else rep(1,periods)
  gap <- drop(c(-w$omega,rep(1/(n-N0),n-N0)) %*% Y)
  pre <- sum(w$lambda*gap[1:T0])
  post <- mean(gap[h==1])
  effect <- post-pre
  i <- factor(row(Y))
  t <- factor(col(Y))
  Z <- if (unit) model.matrix(~ i+t) else model.matrix(~ t)
  # Keep positive-weight cells. QR handles redundant nuisance columns.
  solve_at <- function(om,la) {
    A <- tcrossprod(om,la)
    k <- A > 0
    x <- cbind(Z,as.vector(W))
    lm.wfit(x[k, ,drop=FALSE],as.vector(Y)[k],A[k])
  }
  reg <- solve_at(omega,lambda)
  beta <- unname(tail(reg$coefficients,1))
  other <- solve_at(omega*ifelse(g,5,7),lambda*ifelse(h,2,9))
  # Profile at beta + 1 using fresh nuisance coefficients.
  wt <- tcrossprod(omega,lambda)
  k <- wt>0
  base <- lm.wfit(Z[k,,drop=FALSE],(Y-effect*W)[k],wt[k])
  plus <- lm.wfit(Z[k,,drop=FALSE],(Y-(effect+1)*W)[k],wt[k])
  excess <- sum(wt[k]*(plus$residuals^2-base$residuals^2))
  curvature <- sum(omega*(g-weighted.mean(g,omega))^2) *
    sum(lambda*(h-if(unit) weighted.mean(h,lambda) else 0)^2)
  checks <- c(beta-effect,effect-as.numeric(fit),tail(other$coefficients,1)-beta,
              curvature-excess)
  stopifnot(all(is.finite(checks)),max(abs(checks))<1e-7)
  c(package=as.numeric(fit),regression=beta,post=post,subtracted=pre,
    curvature=curvature,zeroCells=sum(!k),error=max(abs(checks)))
}

# The library chooses eta = n * zeta^2 for the sum-of-squares criterion.
# Use divide-by-n normalization only to display objective comparisons.
weight_problem <- function(Y,N0,T0,fit,time=FALSE) {
  opts <- attr(fit,"opts")
  weights <- attr(fit,"weights")
  A <- Y[1:N0,1:T0,drop=FALSE]
  if (time) {
    b <- rowMeans(Y[1:N0,(T0+1):ncol(Y),drop=FALSE])
    z <- opts$zeta.lambda
    center <- opts$lambda.intercept
    x <- weights$lambda
    steps <- sum(!is.na(weights$lambda.vals))
  } else {
    A <- t(A)
    b <- colMeans(Y[(N0+1):nrow(Y),1:T0,drop=FALSE])
    z <- opts$zeta.omega
    center <- opts$omega.intercept
    x <- weights$omega
    steps <- sum(!is.na(weights$omega.vals))
  }
  if (center) {
    A <- scale(A,scale=FALSE)
    b <- b-mean(b)
  }
  list(A=A,b=as.vector(b),eta=nrow(A)*z^2,x=x,steps=steps)
}

# Use the floating-point QP only to propose an active set. Solve and
# verify all simplex KKT conditions for the supplied binary64 inputs in Q.
certify_weights <- function(problem) {
  A <- problem$A
  b <- problem$b
  eta <- problem$eta
  k <- ncol(A)
  R <- qr.R(qr(rbind(A,sqrt(eta)*diag(k)),tol=0))
  guess <- quadprog::solve.QP(solve(R),crossprod(A,b),cbind(1,diag(k)),
                    c(1,rep(0,k)),meq=1,factorized=TRUE)$solution
  support <- which(guess>1e-8)
  q <- gmp::as.bigq
  mat <- gmp::matrix
  mm <- gmp::`%*%`
  D <- mat(q(A),nrow(A),k)
  H <- mm(t(D),D)+mat(q(diag(k)),k,k)*q(eta)
  f <- mm(t(D),q(b))
  # H_SS w = f_S + nu 1. Choose nu to impose sum w = 1.
  inv <- solve(H[support,support])
  v <- mm(inv,f[support])
  u <- mm(inv,q(rep(1,length(support))))
  nu <- (1-sum(v))/sum(u)
  w <- q(rep(0,k))
  w[support] <- v + nu*u
  reduced <- mm(H,w)-f-nu
  stopifnot(eta>0, sum(w)==1, all(w>=0), all(reduced>=0),all(w*reduced==0))
  opt <- as.numeric(w)
  x <- problem$x
  stopifnot(abs(sum(x)-1)<1e-11,min(x)>=0)
  # Correct any final summation drift before computing the dual bound.
  x <- x/sum(x)
  loss <- function(w) (sum((A%*%w-b)^2)+eta*sum(w^2))/nrow(A)
  grad <- drop(crossprod(A,A%*%x-b))+eta*x
  upper <- 2*(sum(grad*x)-min(grad))/nrow(A)
  diff <- loss(x)-loss(opt)
  stopifnot(diff>= -1e-10,diff<=upper+1e-10)
  list(w=opt,info=c(steps=problem$steps,active=sum(x>0),optimal=sum(opt>0),
         L1=sum(abs(x-opt)),lossGap=diff,upper=upper))
}

# Run each choice of the treated state with the same rule. Preserve the
# original order of the remaining states and refit the tuning parameters.
assignment_test <- function(Y,T0) {
  n <- nrow(Y)
  stats <- parallel::mclapply(seq_len(n),function(i) {
    A <- Y[c((1:n)[-i],i),]
    eval_fit <- function(f) as.numeric(f(A,n-1,T0))
    x <- c(DiD=eval_fit(synthdid::did_estimate),SC=eval_fit(synthdid::sc_estimate),
           SDiD=eval_fit(synthdid::synthdid_estimate))
    c(x,SDiD_DiD=unname(x[3]-x[1]),SC_DiD=unname(x[2]-x[1]),
      SDiD_SC=unname(x[3]-x[2]))
  },mc.cores=5,mc.set.seed=FALSE)
  stopifnot(all(vapply(stats,is.numeric,logical(1))))
  Z <- do.call(rbind,stats)
  rownames(Z) <- rownames(Y)
  R <- apply(abs(Z),2,function(z) rank(-z,ties.method="max"))
  list(table=cbind(estimate=Z[n,],rank=R[n,],p=R[n,]/n),
       top=sort(abs(Z[,"SDiD"]),decreasing=TRUE)[1:5],stats=Z)
}

# Replicate the package's placebo calculation with the same permutations,
# ordering and warm starts. At each draw the last control is pseudo-treated.
placebo_replay <- function(fit,seed=12345,B=200L) {
  setup <- attr(fit,"setup")
  opts <- attr(fit,"opts")
  w <- attr(fit,"weights")
  n <- setup$N0
  stopifnot(nrow(setup$Y)==n+1,dim(setup$X)[3]==0)
  set.seed(seed)
  ids <- replicate(B,sample.int(n),simplify=FALSE)
  run <- function(ind) {
    start <- w$omega[ind[-n]]
    start <- if (sum(start)>0) start/sum(start) else rep(1/(n-1),n-1)
    as.numeric(do.call(synthdid::synthdid_estimate,
      c(list(Y=setup$Y[ind,],N0=n-1,T0=setup$T0,
             weights=list(omega=start,lambda=w$lambda)),opts)))
  }
  draws <- parallel::mclapply(ids,run,mc.cores=5,mc.set.seed=FALSE)
  stopifnot(all(vapply(draws,is.numeric,logical(1))))
  draws <- unlist(draws)
  last <- vapply(ids,function(i) i[n],integer(1))
  by_state <- split(draws,last)
  within <- max(vapply(by_state,function(x) diff(range(x)),numeric(1)))
  se <- sqrt(mean((draws-mean(draws))^2))
  c(draws=B,distinct=length(by_state),within=within,mean=mean(draws),
    se=se,lower=as.numeric(fit)-1.96*se,upper=as.numeric(fit)+1.96*se)
}

# Independent two-pass Frank-Wolfe calculation from the quadratic form.
# The initial objective does not enter the package's stopping test.
replay_fw <- function(problem,opts) {
  A <- problem$A
  b <- problem$b
  eta <- problem$eta
  n <- nrow(A)
  k <- ncol(A)
  G <- crossprod(A)+eta*diag(k)
  f <- drop(crossprod(A,b))
  iterate <- function(x,limit) {
    previous <- Inf
    for(i in seq_len(limit)) {
      g <- drop(G %*% x)-f
      j <- which.min(g)
      d <- -x
      d[j] <- d[j]+1
      if(any(d!=0)) {
        alpha <- max(0,min(1,-sum(g*d)/sum(d*(G%*%d))))
        x <- x+alpha*d
      }
      loss <- (sum((A%*%x-b)^2)+eta*sum(x^2))/n
      if(i>1 && previous-loss<=opts$min.decrease^2) break
      previous <- loss
    }
    list(x=x,steps=i)
  }
  start <- iterate(rep(1/k,k),100L)$x
  start[start<=max(start)/4] <- 0
  ans <- iterate(start/sum(start),opts$max.iter)
  c(error=max(abs(ans$x-problem$x)),steps=ans$steps)
}

gap_figure <- function(Y,N0,T0,fits,path) {
  gaps <- sapply(fits,function(f) {
    w <- attr(f,"weights")$omega
    drop(c(-w,rep(1/(nrow(Y)-N0),nrow(Y)-N0))%*%Y)
  })
  pre <- gaps[1:T0,]
  offsets <- vapply(seq_along(fits),function(j)
    sum(attr(fits[[j]],"weights")$lambda*pre[,j]),numeric(1))
  shifts <- sweep(gaps,2,offsets,"-")
  post <- colMeans(shifts[(T0+1):ncol(Y),])
  stopifnot(max(abs(post-vapply(fits,as.numeric,numeric(1))))<1e-10)
  years <- as.integer(colnames(Y))
  png(path,width=1680,height=1250,res=200,type="cairo",bg="white")
  on.exit(dev.off())
  par(mfrow=c(2,1),mar=c(2.2,3.4,1.7,0.8),oma=c(0.9,0.6,2.2,0.3),
      family="sans",las=1,mgp=c(1.8,0.45,0),tcl=-0.22,cex=0.87,
      col.axis="#36475B",col.main="#142B41")
  palette <- c("#596A87","#BC501A","#007C72")
  draw <- function(z,ytitle,limits) {
    plot(range(years),limits,type="n",axes=FALSE,xlab="",ylab="",xaxs="i",yaxs="i")
    rect(1988.5,limits[1],2000,limits[2],col="#EEF2F6",border=NA)
    ticks <- seq(ceiling(limits[1]/10)*10,if(limits[2]==20) 10 else 0,10)
    abline(h=ticks,col="#D8DFE7",lwd=.7)
    abline(h=0,col="#8F9CA9",lwd=1.1)
    abline(v=1988.5,lty=3,col="#536479")
    axis(1,at=seq(1970,2000,5),lwd=0)
    axis(2,at=ticks,lwd=0)
    title(main=ytitle,adj=0,line=0.4,cex.main=1.04)
    text(1989,limits[2]-diff(limits)*.08,"1989 tax increase",adj=0,
         col="#43556C",cex=.82)
    for(j in 1:3) lines(years,z[,j],col=palette[j],lty=c(2,1,1)[j],lwd=1.9)
  }
  draw(gaps,"California minus donors, packs per capita",c(-55,10))
  legend("topright",inset=c(0,-.31),xpd=NA,lty=c(2,1,1),lwd=2,col=palette,
         legend=c("DiD","Synthetic control","Synthetic DiD"),bty="n",horiz=TRUE,cex=.91)
  draw(shifts,"After subtracting each estimator’s pre-treatment adjustment",c(-40,20))
  cbind(preMean=colMeans(pre),rawRMS=sqrt(colMeans(pre^2)),
        centeredRMS=sqrt(colMeans(scale(pre,scale=FALSE)^2)),subtract=offsets,postAdjusted=post)
}
