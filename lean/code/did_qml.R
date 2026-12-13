# Common adoption at 3. Types share the first two moments for every baseline.
four_dates <- function(n, seed, binary = TRUE, baseline = 0) {
  set.seed(seed)
  v <- 11/14
  y0 <- rnorm(n)
  alpha <- sqrt(v)*rnorm(n) + baseline*y0
  latent <- rnorm(n)
  impact <- 1 + if (binary) sign(latent) else latent
  eps <- sqrt(v/2)*rnorm(n)
  u <- matrix(sqrt(v)*rnorm(n*4),n,4)
  z <- alpha + u + cbind(numeric(n),numeric(n),impact,impact/2 + eps)
  y <- z
  for (t in 1:4) y[,t] <- z[,t] + .4*(if (t == 1) y0 else y[,t-1])
  score <- drop(sweep(z - baseline*y0,2,c(0,0,1,.5)) %*% (c(-4,-4,10,2)/11))
  list(y=y,y0=y0,alpha=alpha,impact=impact,next_delta=impact/2 + eps,
       score=score,oracle=1+if (binary) tanh(score) else score/2)
}

pack_fit <- function(f) {
  c(unlist(f$theta),unlist(f$prior),loglik=f$loglik)
}

# Build moments by propagating the loadings on the seven primitive shocks
# (alpha, impact, epsilon, U_1,...,U_4), then calculate the likelihood by
# sequential regression. Use no design, moment or likelihood helpers from tvhte.
check_fit <- function(panel, p, predicted, ridge = 1e-10) {
  y <- panel$y
  r <- unname(p[1])
  d <- unname(p[2])
  S <- diag(c(p[7:8],p[4],rep(p[3],4)))
  S[1,2] <- S[2,1] <- p[9]
  loading <- cbind(1,c(0,0,1,d),c(0,0,0,1),diag(4))
  for (t in 2:4) loading[t,] <- loading[t,] + r*loading[t-1,]
  mu <- tcrossprod(panel$y0,r^(1:4))
  mu <- sweep(mu,2,drop(loading[,1:2] %*% p[5:6]),"+")
  V <- loading %*% S %*% t(loading) + diag(ridge,4)
  residual <- y - mu
  # Regress each date on earlier dates, computing conditional variance
  # as a Schur complement. Compare to the Cholesky implementation.
  A <- diag(4)
  for (t in 2:4) {
    prev <- seq_len(t-1)
    A[t,prev] <- -solve(V[prev,prev,drop=FALSE],V[prev,t])
  }
  D <- A %*% V %*% t(A)
  w <- sweep(residual %*% t(A),2,sqrt(diag(D)),"/")
  ll <- -.5*(nrow(y)*sum(log(2*pi*diag(D))) + sum(w^2))
  # Predict the two types and both event dates by one covariance solve.
  C <- rbind(diag(7)[1:2,],diag(7)[2,],c(0,d,1,0,0,0,0))
  B <- solve(V,loading %*% S %*% t(C))
  post <- sweep(residual %*% B,2,c(p[5],p[6],p[6],d*p[6]),"+")
  err <- c(whitening=max(abs(D-diag(diag(D)))),loglik=abs(ll-p[10]),
           posterior=max(abs(post-predicted)))
  names(err) <- c("whitening","loglik","posterior")
  stopifnot(all(is.finite(err)),err[1]<1e-10,err[2]<1e-6,err[3]<1e-10)
  err
}

estimate_panel <- function(n, seed, binary=TRUE, baseline=0) {
  panel <- four_dates(n,seed,binary,baseline)
  f <- tvhte::tvhte(panel$y,panel$y0,t0=3,J=1,compute_se=FALSE)
  stopifnot(f$convergence == 0)
  p <- pack_fit(f)
  predicted <- cbind(f$lambda_hat, f$delta_path)
  err <- check_fit(panel,p,predicted)
  mse <- function(x) mean((x-panel$impact)^2)
  loss <- c(fitted=mse(f$lambda_hat[,2]),known=mse(1+panel$score/2),
            oracle=mse(panel$oracle))
  list(panel=panel,par=p,error=err,loss=loss,predicted=predicted)
}

julia_fit <- function(panel, project) {
  files <- replicate(3, tempfile())
  suffix <- c("full","subset","average")
  on.exit(unlink(c(files[1],outer(files[2:3],suffix,paste0))))
  writeLines(apply(cbind(panel$y0,panel$y),1,function(x)
    paste(sprintf("%.17g",x),collapse=",")),files[1])
  status <- system2("julia",c("--startup-file=no","--threads=1",
    shQuote(paste0("--project=",project)), "../code/did_qml.jl",files),
    stdout=TRUE,env=c("LD_LIBRARY_PATH=","OPENBLAS_NUM_THREADS=1","JULIA_NUM_PRECOMPILE_TASKS=2"))
  stopifnot(is.null(attr(status,"status")))
  cat(status,"\n")
  read_fit <- function(s) {
    if (!file.exists(paste0(files[2],s))) return(NULL)
    p <- scan(paste0(files[2],s),quiet=TRUE)
    pred <- as.matrix(read.table(paste0(files[3],s)))
    data <- panel
    if (s == "subset") {
      data$y <- panel$y[1:500,]
      data$y0 <- panel$y0[1:500]
    }
    list(par=p,predicted=pred,error=check_fit(data,p,pred))
  }
  fits <- lapply(setNames(suffix,suffix),read_fit)
  stopifnot(!is.null(fits$subset),!is.null(fits$average))
  fits
}

# Expected twice negative log likelihood up to a constant for arbitrary
# trial slopes and prior moments. Work on the lag-adjusted scale. The
# map from Y to this scale is triangular with unit diagonal.
population_fit <- function(baseline, slope) {
  v <- 11/14
  b <- c(0,0,1,.5)
  noise <- diag(c(v,v,v,1.5*v)) + v
  pooled <- noise + baseline^2 + tcrossprod(b)
  # Columns of H multiply independent variables with variances in s.
  # The first two are Y0 and alpha - E[alpha | Y0].
  H <- cbind(baseline,1,b,c(0,0,0,1),diag(4))
  s <- c(1,v,1,v/2,rep(v,4))
  lag <- matrix(0,4,8)
  lag[1,1] <- 1
  for (t in 2:4) lag[t,] <- .4*lag[t-1,] + H[t-1,]
  lag_mean <- c(0,0,0,1)
  residual <- H - (slope-.4)*lag
  E <- residual %*% diag(s) %*% t(residual) + tcrossprod((slope-.4)*lag_mean)
  sum(diag(solve(pooled,E))) + as.numeric(determinant(pooled,logarithm=TRUE)$modulus)
}

risk_check <- function() {
  v <- 11/14
  b <- c(0,0,1,.5)
  V <- diag(c(v,v,v,1.5*v)) + v
  w <- solve(V,b)
  stopifnot(max(abs(w-c(-4,-4,10,2)/11))<1e-14,abs(sum(b*w)-1)<1e-14,
            max(abs(solve(V+tcrossprod(b),b)-w/2))<1e-14)
  # Symmetry permits averaging over the positive type alone.
  quad <- function(f) integrate(function(x) f(x)*dnorm(x,1), -Inf, Inf,
                                rel.tol=1e-12)$value
  linear <- quad(function(x) (x/2-1)^2)
  oracle <- quad(function(x) (tanh(x)-1)^2)
  stopifnot(abs(linear-.5)<1e-12,oracle<linear,
            abs(oracle-quad(function(x) 1-tanh(x)^2))<1e-12)
  c(affine=linear,oracle=oracle,ratio=linear/oracle,
    normalized=(linear-oracle)/(oracle+1))
}

refit <- function(panel) {
  f <- tvhte::tvhte(panel$y,panel$y0,t0=3,J=1,compute_se=FALSE,
    control=list(maxit=1000,reltol=1e-12,ndeps=rep(1e-5,9)))
  stopifnot(f$convergence == 0)
  p <- pack_fit(f)
  pred <- cbind(f$lambda_hat,f$delta_path)
  list(par=p,predicted=pred,error=check_fit(panel,p,pred))
}
