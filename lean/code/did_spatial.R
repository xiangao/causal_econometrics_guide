# Use the public functions from a temporary installation. Keep a record
# of numerical warnings even when fitting the two exposures in parallel.
recordWarnings <- function(expr) {
  notes <- character()
  result <- withCallingHandlers(expr,warning=function(w) {
    notes <<- c(notes,conditionMessage(w))
    invokeRestart("muffleWarning")
  })
  list(value=result,notes=notes)
}

# Recreate the vignette's panel verbatim from the two original input
# files. Only evaluate these two local blocks at the documented revision.
vignettePanel <- function(rroot,basedir) {
  v <- readLines(file.path(rroot,"vignettes/brazil_amazon.Rmd"))
  block <- function(start,end) {
    i <- grep(start,v,fixed=TRUE)
    j <- grep(end,v,fixed=TRUE)
    stopifnot(length(i)==1L,length(j)==1L,i<j)
    x <- v[i:(j-1L)]
    eval(parse(text=x[!grepl("^```",x)]),envir=parent.frame())
  }
  block("d <- read_dta","## Estimating the dynamic")
  block("covs <- c(","est_g0 <- did_int")
  list(panel=panel,covs=covs,stable=stable_34,raw=d)
}

replay <- function(panel,covs,g) {
  recordWarnings(did_int_staggered(data=panel,yname="share_def_pp",
       time="year",id="muni_ID",cohort="cohort",exposure="G_it",g=g,
       covariates=covs,pre_period=2007,cohorts=2008,times=2008:2011,trim=.01))
}

riskSet <- function(panel,t) {
  at <- panel[panel$year==t & (panel$cohort==2008 | panel$cohort>t),]
  pre <- panel[panel$year==2007,c("muni_ID","share_def_pp")]
  names(pre)[2] <- "Y0"
  d <- merge(at,pre,by="muni_ID")
  stopifnot(nrow(d)==nrow(at),!anyDuplicated(d$muni_ID))
  d$W <- as.integer(d$cohort==2008)
  d$dy <- d$share_def_pp-d$Y0
  d
}

# For n <= 9 rows, a nonsingular square minor certifies that every
# response vector can be fitted. The witness uses exact rationals
# representing the stored binary doubles, including all nine columns.
certificate <- function(X,hit,kept) {
  A <- gmp::as.bigq(X)
  times <- gmp::`%*%`
  q <- ncol(X)
  use <- which(hit)
  if (length(use)>=q) {
    pick <- use[qr(t(X[use,,drop=FALSE]))$pivot[seq_len(q)]]
    H <- A[pick,]
    stopifnot(all(times(H,solve(H))==gmp::as.bigq(diag(q))))
    return(c(rank=q,free=0))
  }
  B <- A[use,]
  stopifnot(sum(kept)==length(use))
  inv <- solve(B[,which(kept)])
  for (j in which(!kept)) {
    v <- gmp::as.bigq(rep(0,q))
    v[j] <- 1
    v[which(kept)] <- -times(inv,B[,j])
    stopifnot(all(times(B,v)==0))
    denom <- sum(times(A,v))
    if (denom!=0) {
      v <- v*gmp::as.bigq(nrow(X))/denom
      stopifnot(all(times(B,v)==0),sum(times(A,v))==nrow(X))
      return(c(rank=length(use),free=1))
    }
  }
  stop("No direction with nonzero mean")
}

auditCell <- function(d,covs,t,g,rows,coefJulia) {
  out <- recordWarnings(did_int_2x2(d,"share_def_pp","Y0","W","G_it",g,covs,trim=.01))
  a <- out$value
  m <- a$models
  probs <- vapply(m[c("p","pi1","pi0")],predict,newdata=d,type="response",
                  FUN.VALUE=numeric(nrow(d)))
  keep <- rowSums(probs>.01 & probs<.99)==3
  stopifnot(identical(unname(which(keep)),unname(a$keep_idx)))
  Z <- d[keep,]
  q <- probs[keep,]
  X <- cbind("(Intercept)"=1,as.matrix(Z[,covs]))
  T <- Z$W==1 & Z$G_it==g
  C <- Z$W==0 & Z$G_it==g
  b <- coef(m$m1)
  stopifnot(identical(colnames(X),names(b)),m$m0$rank==ncol(X))
  proof <- certificate(X,T,!is.na(b))
  proof0 <- certificate(X,C,rep(TRUE,ncol(X)))
  stopifnot(proof["rank"]==m$m1$rank,proof0["rank"]==m$m0$rank)
  b[is.na(b)] <- 0
  f1 <- drop(X%*%b)
  f0 <- drop(X%*%coef(m$m0))
  score <- function(f) f-f0 + T/(q[,1]*q[,2])*(Z$dy-f) -
          C/((1-q[,1])*q[,3])*(Z$dy-f0)
  psi <- score(f1)
  n <- length(psi)
  stopifnot(abs(mean(psi)-a$estimate)<1e-9,max(abs(psi-mean(psi)-a$influence))<1e-8,
            abs(sqrt(sum((psi-mean(psi))^2))/n-a$se)<1e-9)
  ja <- rows[rows$year==t & rows$g==g,]
  jb <- coefJulia[coefJulia$year==t & coefJulia$g==g,]
  stopifnot(!anyDuplicated(ja$muni_ID),identical(sort(ja$muni_ID),sort(as.integer(Z$muni_ID))),
            setequal(jb$term,names(b)))
  ja <- ja[match(Z$muni_ID,ja$muni_ID),]
  fJ <- drop(X%*%jb$coefficient[match(names(b),jb$term)])
  stopifnot(max(abs(fJ-ja$fit1))<1e-7)
  # Keep the R propensities and control fit. Replace only the treated
  # prediction with the Julia extension evaluated on the retained rows.
  swapped <- score(fJ)
  reverse <- recordWarnings(did_int_2x2(d,"share_def_pp","Y0","W","G_it",g,
                                        rev(covs),trim=.01))$value
  stopifnot(all(reverse$keep_idx==a$keep_idx))
  stat <- data.frame(g=g,t=t,risk=nrow(d),n=n,nt=sum(T),nc=sum(C),
    p_only=sum(probs[,1]>=.01),rank=unname(proof["rank"]),free=unname(proof["free"]),
    R=mean(psi),Julia=mean(ja$signal),R_swapped=mean(swapped),reverse=reverse$estimate,
    train_gap=max(abs(f1[T]-fJ[T])),outside_gap=mean(fJ-f1),
    score_gap=max(abs(swapped-ja$signal)),se=a$se,
    R_zero=paste(names(b)[is.na(coef(m$m1))],collapse=", "),
    Julia_zero=paste(jb$term[jb$coefficient==0],collapse=", "))
  list(stat=stat,ids=Z$muni_ID,psi=psi,influence=a$influence,notes=out$notes,
       keep=keep,p=probs,T=T,C=C)
}

writePanel <- function(panel,path) {
  exact <- lapply(panel,function(x) sprintf("%.17g",as.numeric(x)))
  stopifnot(all(vapply(names(exact), function(nm)
    all(as.numeric(exact[[nm]])==panel[[nm]]),logical(1))))
  write.table(as.data.frame(exact),path,quote=FALSE,row.names=FALSE,sep="\t")
}

stackAudit <- function(cells,fit,julia,rows,g) {
  a <- do.call(rbind,lapply(cells,function(x) x$stat))
  p <- fit$value$per_cell
  ja <- julia[julia$g==g,]
  j <- ja[match(p$time,ja$year),]
  js <- ja[ja$year==0,]
  stopifnot(all(a$t==p$time),all(a$n==p$n_total),all(a$n==j$n),
            all(a$risk==p$n_total+p$n_dropped),all(a$nt+a$nc==p$n_at_g),
            max(abs(a$R-p$estimate))<1e-9,max(abs(a$se-p$se))<1e-9,
            max(abs(a$Julia-j$estimate))<1e-9)
  ids <- unique(unlist(lapply(cells,function(x) x$ids)))
  N <- length(ids)
  M <- S <- J <- matrix(0,N,nrow(a))
  for (k in seq_along(cells)) {
    x <- cells[[k]]
    ii <- match(x$ids,ids)
    M[ii,k] <- 1
    S[ii,k] <- x$psi
    jr <- rows[rows$g==g & rows$year==a$t[k],]
    J[match(jr$muni_ID,ids),k] <- jr$signal
    stopifnot(max(abs(fit$value$influence[[k]]-x$influence))<1e-9)
  }
  count <- sum(M)
  theta <- sum(S)/count
  joint <- function(s) s-sweep(M,2,colSums(s)/colSums(M),"*")
  se <- function(s) sqrt(sum(rowSums(joint(s))^2))/count
  stopifnot(abs(theta-fit$value$agg$simple$estimate)<1e-9,
            abs(se(S)-fit$value$agg$simple$se)<1e-9,
            abs(sum(J)/count-js$estimate)<1e-9,abs(se(J)-js$se)<1e-9)
  held <- rowSums(joint(S))/count
  moving <- rowSums(S-M*theta)/count
  # Central differences perturb all appearances of a given id.
  value <- function(h) {
    num <- sweep(h*S,2,colSums(S),"+")
    den <- sweep(h*M,2,colSums(M),"+")
    cbind(held=drop((num/den)%*%(colSums(M)/count)),
          moving=rowSums(num)/rowSums(den))
  }
  h <- .0001
  error <- max(abs((value(h)-value(-h))/(2*h)-cbind(held,moving)))
  stopifnot(error<1e-8,abs(sum(held))<1e-9,abs(sum(moving))<1e-9)
  data.frame(g=g,units=N,memberships=count,R=theta,Julia=sum(J)/count,
    reverse=weighted.mean(a$reverse,a$n),equal_years=mean(a$R),R_se=se(S),Julia_se=se(J),
    diagonal=sqrt(sum(joint(S)^2))/count,moving=sqrt(sum(moving^2)),derivative_error=error)
}
