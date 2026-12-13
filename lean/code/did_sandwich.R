# Source did_qml.R first for four_dates() and pack_fit().
build_ad <- function(src) {
  work <- tempfile()
  dir.create(work)
  stopifnot(file.copy(src,work))
  old <- setwd(work)
  on.exit(setwd(old))
  stopifnot(TMB::compile(basename(src),flags="-O1 -g0",openmp=FALSE)==0)
  dyn.load(file.path(work,TMB::dynlib("did_sandwich")))
}

truth <- c(r=.4,d=.5,u=11/14,e=11/28,alpha=0,impact=1,a=11/14,v=1,cor=0)
trans <- function(x) {
  c(atanh(x[1:2]),log(x[3:4]),x[5:6],log(x[7:8]),atanh(x[9]))
}
natural <- function(p) {
  setNames(c(tanh(p[1:2]),exp(p[3:4]),p[5:6],exp(p[7:8]),tanh(p[9])),names(truth))
}
jac <- function(x) c(1-x[1:2]^2,x[3:4],1,1,x[7:8],1-x[9]^2)
tape <- function(ridge=0) {
  TMB::MakeADFun(list(ridge=ridge),list(p=trans(truth),M=diag(6)),
                 DLL="did_sandwich",hessian=TRUE,silent=TRUE)
}

# x = m + B z, where z contains standardized independent inputs
# (baseline, intercept, centered impact, innovation, u1,...,u4).
population_ad <- function(obj) {
  B <- matrix(0,6,8)
  B[2,1] <- 1
  B[3:6,2:8] <- cbind(1,c(0,0,1,.5),c(0,0,0,1),diag(4)) %*%
    diag(sqrt(c(11/14,1,11/28,rep(11/14,4))))
  for(i in 3:6) B[i,] <- B[i,] + .4*B[i-1,]
  m <- c(1,0,0,0,1,.9)
  par <- c(trans(truth),tcrossprod(m)+tcrossprod(B))
  H <- obj$he(par)
  A <- H[1:9,1:9]
  Q <- lapply(1:9,function(j) matrix(H[-(1:9),j],6))
  quad <- sapply(Q,function(q) c(crossprod(B,q %*% B)))
  lin <- sapply(Q,function(q) 2*crossprod(B,q %*% m))
  J <- 2*crossprod(quad)+crossprod(lin)
  k <- quad[3+2*8,]
  G <- solve(A)
  V <- G %*% (J-2*tcrossprod(k)) %*% G
  err <- c(score=max(abs(obj$gr(par)[1:9])),gaussian=max(abs(J-A)),
           column=max(abs(k+A[,8])),binary=max(abs(V-G+2*diag(9)[,8,drop=FALSE] %*%
             diag(9)[8,,drop=FALSE])))
  stopifnot(all(err < 1e-10),min(eigen(A,symmetric=TRUE)$values)>0)
  sd <- cbind(gaussian=sqrt(diag(G)),binary=sqrt(diag(V)))*jac(truth)
  rownames(sd) <- names(truth)
  list(error=err,sd=sd)
}

data_ad <- function(panel) {
  X <- cbind(1,panel$y0,panel$y)
  Z <- X[,rep(1:6,6)]*X[,rep(1:6,each=6)]
  list(Z=Z,M=colMeans(Z))
}

sandwich <- function(obj,data,p) {
  par <- c(p,data$M)
  H <- obj$he(par)
  A <- H[1:9,1:9]
  G <- chol2inv(chol(A))
  S <- data$Z %*% H[-(1:9),1:9]
  n <- nrow(S)
  stopifnot(max(abs(colMeans(S)-obj$gr(par)[1:9])) < 1e-10)
  V <- crossprod(S %*% G)/n
  x <- natural(p)
  list(x=x,vcov=G/n,model=jac(x)*sqrt(diag(G)/n),
       robust=jac(x)*sqrt(diag(V)/n),grad=max(abs(colMeans(S))),
       loglik= -n*obj$fn(par))
}

check_package <- function(panel) {
  fit <- tvhte::tvhte(panel$y,panel$y0,t0=3,J=1,compute_se=TRUE,
                      control=list(maxit=1000,reltol=1e-13))
  stopifnot(fit$convergence==0)
  x <- unname(pack_fit(fit)[1:9])
  x[9] <- x[9]/sqrt(prod(x[7:8]))
  res <- sandwich(tape(1e-10),data_ad(panel),trans(x))
  err <- c(loglik=abs(res$loglik-fit$loglik),
           vcov=max(abs(res$vcov-fit$vcov)),se=max(abs(res$model-unlist(fit$se))))
  stopifnot(err[1]<1e-6,err[2]<1e-6,err[3]<1e-5)
  list(error=err,score=res$grad,
       se=cbind(tvhte=unlist(fit$se),model=res$model,sandwich=res$robust))
}

trial <- function(panel,obj) {
  data <- data_ad(panel)
  fn <- function(p) obj$fn(c(p,data$M))
  gr <- function(p) obj$gr(c(p,data$M))[1:9]
  start <- trans(c(.25,.25,1,.5,0,.8,1,.8,0))
  fit <- optim(start,fn,gr,method="BFGS",control=list(maxit=300,reltol=1e-13))
  stopifnot(fit$convergence==0)
  p <- fit$par
  for (k in 1:5) {
    if (max(abs(gr(p))) < 1e-11) break
    p <- p - solve(obj$he(c(p,data$M))[1:9,1:9],gr(p))
  }
  res <- sandwich(obj,data,p)
  stopifnot(res$grad < 1e-9, fn(p) <= fit$value+1e-11)
  c(res$x,res$model,res$robust,res$grad)
}

replications <- function(n,reps,cores=5) {
  obj <- tape()
  force(obj)
  z <- parallel::mclapply(seq_len(reps),function(i) {
    rbind(trial(four_dates(n,41000+i,FALSE),obj),
          trial(four_dates(n,41000+i,TRUE),obj))
  },mc.cores=min(6L,cores),mc.set.seed=FALSE)
  stopifnot(all(vapply(z,is.matrix,logical(1))))
  a <- do.call(rbind,z)
  stopifnot(all(is.finite(a)))
  cat("Largest absolute mean score",max(a[,28]),"\n")
  tab <- function(i) {
    x <- a[i,1:9]
    model <- a[i,10:18]
    robust <- a[i,19:27]
    hit <- function(se) abs(sweep(x,2,truth,"-")) <= qnorm(.975)*se
    delta <- hit(model)-hit(robust)
    cbind(sd=apply(x,2,sd)*sqrt(n),model=colMeans(model)*sqrt(n),
          robust=colMeans(robust)*sqrt(n),
          coverM=colMeans(hit(model)),coverR=colMeans(hit(robust)),
          gapSE=apply(delta,2,sd)/sqrt(reps))
  }
  list(gaussian=tab(seq_len(reps)*2-1),binary=tab(seq_len(reps)*2))
}
