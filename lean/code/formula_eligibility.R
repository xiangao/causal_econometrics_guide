# Chapter 16. Keep the book's outcome shocks and policy assignments fixed.
eligibility_book <- function(book="~/projects/books/causal_econometrics_guide") {
    library(tidyverse)
    library(fixest)
    library(knitr)
    library(parallel)
    setFixest_nthreads(1)
    cur <- setwd(path.expand(book))
    on.exit(setwd(cur))
    lines <- readLines("recentered-instruments.qmd",warn=FALSE)
    start <- which(lines=="#| label: ri-mc")
    stopifnot(length(start)==1L)
    end <- min(which(seq_along(lines)>start & lines=="```"))
    e <- new.env(parent=globalenv())
    invisible(capture.output(eval(parse(text=lines[(start+1):(end-1)]),envir=e)))
    cache <- eligibility_cache()
    for (k in c("people","pool","draws","beta_true","mu","gener","mc"))
        stopifnot(isTRUE(all.equal(e[[k]],cache[[k]],check.attributes=FALSE,tolerance=1e-11)))
    e
}

eligibility_cache <- function(book="~/projects/books/causal_econometrics_guide") {
    file <- Sys.glob(file.path(path.expand(book),"recentered-instruments_cache/html/ri-mc_*.rdb"))
    stopifnot(length(file)==1L)
    cache <- new.env()
    lazyLoad(sub("[.]rdb$","",file),envir=cache)
    cache
}

eligibility_replay <- function(e) {
    center <- function(v) v-mean(v)
    m <- center(e$mu)
    mm <- sum(m^2)
    s <- e$people$state
    n <- length(s)
    states <- length(unique(s))
    truth <- e$beta_true
    stopifnot(states==ncol(e$draws),all(e$draws %in% e$pool),all(sort(unique(s))==seq_len(states)))
    one <- function(j) {
        t <- e$draws[j,s]
        x <- as.numeric(e$people$income < t)
        y <- truth*x+e$people$eps
        a <- sum(m*x)/mm
        z <- cbind(OLS=center(x),National=center(e$gener[match(t,e$pool)]),
                   Recentered=center(x-e$mu),Controlled=center(x)-a*m)
        den <- colSums(z*x)
        stopifnot(all(den>0))
        b <- colSums(z*y)/den
        resid <- center(y)-outer(center(x),b)
        resid[,4] <- resid[,4]-m*sum(m*resid[,4])/mm
        score <- rowsum(z*resid,s)
        se <- sqrt(colSums(score^2)*states/(states-1)*(n-1)/(n-c(2,2,2,3)))/den
        r2 <- den^2/(colSums(z^2)*sum(center(x)^2))
        r2[c(1,4)] <- NA_real_
        gap <- (a-1)*sum(m*(y-b[4]*x))/den[3]
        list(mc=rbind(est=b,se=se,r2=r2),a=a,gap=unname(gap),
             stage=den[-1],null=colSums(z[,-1]*e$people$eps))
    }
    out <- parallel::mclapply(seq_len(nrow(e$draws)),one,mc.cores=4)
    lapply(setNames(names(out[[1]]),names(out[[1]])),function(key)
        simplify2array(lapply(out,`[[`,key)))
}

# Integrate each state's contribution over its four possible policies.
eligibility_design <- function(e,r) {
    center <- function(x) x-mean(x)
    x <- 1*outer(e$people$income,e$pool,"<")
    s <- e$people$state
    n <- nrow(x)
    m <- center(rowMeans(x))
    mm <- sum(m^2)
    u <- center(e$people$eps)
    v <- u-m*sum(m*u)/mm
    d <- x-rowMeans(x)
    f <- matrix(center(colMeans(x)),n,ncol(x),byrow=TRUE)
    stopifnot(max(abs(e$mu-rowMeans(x)),abs(e$gener-colMeans(x)))<1e-14)
    by_state <- function(x) rowsum(x,s)
    moment <- function(x) sum(rowMeans(x))
    design <- function(z,res,partial=FALSE) {
        h <- by_state(z*res)
        stopifnot(max(abs(rowMeans(h)))<1e-10)
        cross <- moment(z*x)
        den <- cross-moment(by_state(z)*by_state(x))/n
        if (partial) den <- den-moment(by_state(z*m)^2)/mm
        c(signal=cross/n,stage=den,score_sd=sqrt(moment(h^2)),
          linear_sd=sqrt(moment(h^2))/den)
    }
    theory <- rbind(National=design(f,u),Recentered=design(d,u),Controlled=design(d,v,TRUE))
    stopifnot(max(abs(theory[1:2,"signal"]-c(mean(center(e$gener)^2),
        mean(e$mu*(1-e$mu)))))<1e-13,
        max(abs(r$null/r$stage-(r$mc["est",-1,]-e$beta_true)))<1e-10,
        max(abs(r$gap-(r$mc["est",3,]-r$mc["est",4,])))<1e-10)
    stopifnot(abs(mean((d-f)^2)-diff(theory[1:2,"signal"]))<1e-13)
    # Reconstruct the null scores by indexing state totals, with no fits.
    policy <- matrix(match(e$draws,e$pool),nrow(e$draws))
    lookup <- function(z) {
        h <- by_state(z)
        rowSums(matrix(h[cbind(c(col(policy)),c(policy))],nrow(policy)))
    }
    scores <- rbind(lookup(f*u),lookup(d*u),lookup(d*v))
    den <- function(z) lookup(z*x)-lookup(z)*lookup(x)/n
    stages <- rbind(den(f),den(d),den(d)-lookup(d*m)*lookup(x*m)/mm)
    stopifnot(max(abs(scores-r$null),abs(stages-r$stage))<1e-9)
    w <- cbind(National=rowMeans(f*x),Recentered=rowMeans(d*x))
    stopifnot(min(w)> -1e-12,max(abs(w[,2]-e$mu*(1-e$mu)))<1e-13)
    shares <- rowsum(w,e$mu)
    list(weights=cbind(n=as.vector(table(e$mu)),sweep(shares,2,colSums(shares),"/")),
         theory=cbind(theory,draw_stage=rowMeans(r$stage),draw_score_sd=apply(r$null,1,sd),
                      draw_sd=apply(r$mc["est",-1,],1,sd)))
}
