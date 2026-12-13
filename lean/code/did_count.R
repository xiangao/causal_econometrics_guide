# Independent calculations for the never-treated Poisson and logit fits.
countPanel <- function() {
  set.seed(42)
  alpha <- rnorm(400)*.3
  d <- data.frame(id=rep(1:400,each=6),year=rep(1:6,400))
  d$cohort_grp <- (d$id-1)%/%100+1
  d$first_treat <- c(3,4,5,0)[d$cohort_grp]
  d$treated <- with(d,first_treat>0 & year>=first_treat)
  d$unit_fe <- alpha[d$id]
  d$log_mu <- with(d,1+.2*year+unit_fe+.4*treated)
  d$count <- rpois(nrow(d),exp(d$log_mu))
  d
}

countCells <- function(d) {
  key <- function(g,t) paste(g,t,sep=".")
  g <- d$first_treat
  t <- d$year
  tab <- expand.grid(g=sort(unique(g)),t=sort(unique(t)))
  cell <- function(g,t) match(key(g,t),key(tab$g,tab$t))
  k <- cell(g,t)
  membership <- outer(k,seq_len(nrow(tab)),"==")*1
  n <- colSums(membership)
  stopifnot(all(n>0),all(table(d$id,t)==1),!anyNA(k))
  W <- sweep(membership,2,n,"/")
  # Rows give the four indices in each comparison, including the
  # duplicated entries when t is the reference date.
  r <- which(tab$g>0)
  r <- r[order(tab$g[r],tab$t[r])]
  a <- tab$g[r]
  s <- tab$t[r]
  ix <- cbind(now=r,base=cell(a,a-1),control=cell(0,s),prior=cell(0,a-1))
  event <- s-a
  target <- cbind(ATT=event>=0,outer(event,sort(unique(event)),"=="))
  colnames(target)[-1] <- paste0("e",sort(unique(event)))
  target <- target*n[r]
  M <- sweep(target,2,colSums(target),"/")
  A <- diag(nrow(tab))
  H <- A[r,]-A[ix[,2],]-A[ix[,3],]+A[ix[,4],]
  # Common design to evaluate every coefficient, including the base
  # cohort's intercept and main effects, from the sample cell means.
  B <- model.matrix(~factor(g)+factor(t),tab)
  free <- event!=-1
  X <- cbind(B,A[,r[free]])
  stopifnot(qr(X)$rank==nrow(tab),all(is.finite(M)),!anyNA(ix))
  list(tab=tab,k=k,W=W,ix=ix,M=M,H=H,X=X,n=n,event=event,free=free,
       names=paste0(".Dtreat:first_treat::",a,":year::",s))
}

responseFit <- function(d,p,binary=FALSE) {
  y <- if (binary) as.numeric(d$count>=6) else d$count
  m <- drop(crossprod(p$W,y))
  stopifnot(all(m>0),!binary || all(m<1))
  z <- if (binary) qlogis(m) else log(m)
  slope <- if (binary) m*(1-m) else m
  b <- drop(p$H%*%z)
  r <- p$ix[,1]
  z0 <- z[r]-b
  mu0 <- if (binary) plogis(z0) else exp(z0)
  effect <- m[r]-mu0
  # Each row of D is a cluster contribution to the vector of means.
  D <- rowsum(p$W*(y-m[p$k]),d$id)
  index <- sweep(D,2,slope,"/")
  coefs <- solve(p$X,z)
  coefScore <- index%*%t(solve(p$X))
  delta0 <- index[,r]-index%*%t(p$H)
  slope0 <- if (binary) mu0*(1-mu0) else mu0
  cellScore <- D[,r]-sweep(delta0,2,slope0,"*")
  G <- nrow(D)
  ssc <- G/(G-1)*(nrow(d)-1)/(nrow(d)-length(m))
  V <- crossprod(cellScore%*%p$M)*ssc
  summary <- data.frame(estimate=drop(crossprod(p$M,effect)),se=sqrt(diag(V)))
  list(m=m,b=b,mu0=mu0,effect=effect,V=V,summary=summary,
       coefs=coefs,vcov=crossprod(coefScore)*ssc,score=cellScore)
}

packageResponse <- function(d,p,z,binary=FALSE) {
  d$response <- if (binary) as.numeric(d$count>=6) else d$count
  m <- etwfe::etwfe(response~1,tvar=year,gvar=first_treat,data=d,
        family=if (binary) "binomial" else "poisson",cgroup="never",vcov=~id)
  stopifnot(attr(m,"etwfe")$fe=="none",attr(vcov(m,attr=TRUE),"df.K")==nrow(p$tab),
            identical(tail(names(coef(m)),sum(p$free)),p$names[p$free]))
  a <- as.data.frame(etwfe::emfx(m))
  e <- as.data.frame(etwfe::emfx(m,type="event",post_only=FALSE))
  at <- c("ATT",paste0("e",e$event))
  stopifnot(setequal(at,rownames(z$summary)),is.na(e$std.error[e$event==-1]),
            abs(e$estimate[e$event==-1])<1e-12)
  ref <- z$summary[at,]
  err <- c(mean=max(abs(fitted(m)-z$m[p$k])),coef=max(abs(coef(m)-z$coefs)),
           vcov=max(abs(vcov(m)-z$vcov)),margin=max(abs(c(a$estimate,e$estimate)-ref$estimate)),
           se=max(abs(c(a$std.error,e$std.error[e$event!=-1])-ref$se[at!="e-1"])))
  X <- p$X[p$k,]
  score <- rowsum(X*(d$response-fitted(m)),d$id)
  covariance <- function(w) {
    L <- score%*%solve(crossprod(X,X*w))
    crossprod(L)*nrow(L)/(nrow(L)-1)*(nrow(X)-1)/(nrow(X)-ncol(X))
  }
  w <- if (binary) fitted(m)*(1-fitted(m)) else fitted(m)
  diagnostics <- c(last_weight=max(abs(m$irls_weights-w)),
     covariance_at_mean=max(abs(covariance(w)-z$vcov)),
     covariance_at_last=max(abs(covariance(m$irls_weights)-vcov(m))))
  list(err=err,diag=diagnostics,events=e,coef=coef(m),att=a)
}

unitResponse <- function(d,p,z) {
  d$.Dtreat <- with(d,year!=first_treat-1L)
  f <- fixest::fepois(count ~ .Dtreat:i(first_treat,i.year,ref=0) | id+year,
       data=d,vcov=~id,fixef.tol=1e-9,glm.tol=1e-11,notes=FALSE)
  row <- rowsum(d$count,d$id)
  col <- z$m*p$n
  block <- rowsum(d$count,match(d$first_treat,sort(unique(d$first_treat))))
  profiled <- row[d$id,1]*col[p$k]/block[match(d$first_treat,sort(unique(d$first_treat))),1]
  b <- numeric(nrow(p$M))
  b[p$free] <- coef(f)[p$names[p$free]]
  perRow <- numeric(nrow(d))
  i <- match(p$k,p$ix[,1])
  take <- !is.na(i)
  perRow[take] <- fitted(f)[take]*(1-exp(-b[i[take]]))
  cells <- drop(crossprod(p$W[,p$ix[,1]],perRow))
  stopifnot(all(row>0),all(col>0),length(coef(f))==sum(p$free))
  c(profile=max(abs(profiled-fitted(f))),coefficient=max(abs(b-z$b)),
    effect=max(abs(cells-z$effect)),ATT=mean(perRow[d$treated]))
}

# The bound on the omitted expectation is E[Y 1{Y>K}].
logMean <- function(mu,K=180L) {
  stopifnot(all(mu>0),max(mu*ppois(K-1L,mu,lower.tail=FALSE))<1e-14)
  vapply(mu,function(x) sum(log1p(0:K)*dpois(0:K,x)),numeric(1))
}

linearResponse <- function(d) {
  d$log_count <- log1p(d$count)
  m <- etwfe::etwfe(log_count~1,tvar=year,gvar=first_treat,data=d,vcov=~id)
  a <- as.data.frame(etwfe::emfx(m))
  panel <- makePanel(with(d,data.frame(id=id,t=year,g=first_treat,y=log_count,x=0)))
  results <- linearFit(panel,"notyet",FALSE)
  truth <- with(d,logMean(exp(log_mu)))
  untreated <- with(d,logMean(exp(log_mu-.4*treated)))
  att <- mean((truth-untreated)[d$treated])
  W <- drop(results$W%*%results$M[,1])
  order <- with(d,order(year,id))
  expected <- sum(W*truth[order])
  bias <- sum(W*untreated[order])
  stopifnot(abs(att+bias-expected)<1e-10,
            abs(a$estimate-results$agg[1,1])<1e-10,
            abs(a$std.error-results$agg[1,2])<1e-6,
            all((truth-untreated)[d$treated]>0),all((truth-untreated)[d$treated]<.4))
  c(log_parameter=.4,transformed_ATT=att,trend=bias,expected=expected,
    estimate=a$estimate,se=a$std.error)
}

# Change each cluster's weight, leaving the target aggregation fixed.
# This check perturbs the sample rather than the fitted coefficients.
checkDerivative <- function(d,p,z,binary=FALSE,h=1e-4) {
  y <- if (binary) as.numeric(d$count>=6) else d$count
  mass <- rowsum(p$W,d$id)
  sums <- rowsum(p$W*y,d$id)
  raw <- matrix(z$m,nrow(mass),ncol(mass),byrow=TRUE)
  response <- function(r) {
    mu <- (raw+r*sums)/(1+r*mass)
    ix <- p$ix
    pred <- if (binary) {
      plogis(qlogis(mu[,ix[,2]])+qlogis(mu[,ix[,3]])-qlogis(mu[,ix[,4]]))
    } else {
      mu[,ix[,2]]*mu[,ix[,3]]/mu[,ix[,4]]
    }
    mu[,ix[,1]]-pred
  }
  max(abs((response(h)-response(-h))/(2*h)-z$score))
}
