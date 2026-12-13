# Chapter 14, local randomization after Equation 11.
lottery_book <- function(book="~/projects/books/causal_econometrics_guide") {
    library(dplyr)
    src <- readLines(file.path(book,"iv-rdd.qmd"),warn=FALSE)
    e <- new.env(parent=globalenv())
    for (j in c(5,8)) {
        i <- which(startsWith(src,paste0("```{r rdd",j,",")))
        stopifnot(length(i)==1L)
        end <- min(which(seq_along(src)>i & src=="```"))
        if (j==5) end <- which(startsWith(src,"vet <- vet %>%  filter(abs(qob_minus_kw) < 12)"))+1L
        stopifnot(length(end)==1L,end>i)
        invisible(capture.output(eval(parse(text=src[(i+1):(end-1)]),envir=e)))
    }
    cache <- new.env()
    file <- Sys.glob(file.path(path.expand(book),"iv-rdd_cache/html/rdd8_*.rdb"))
    stopifnot(length(file)==1L)
    lazyLoad(sub("[.]rdb$","",file),envir=cache)
    for (k in c("fs_lr","itt_lr","iv_lr"))
        stopifnot(isTRUE(all.equal(e[[k]],cache[[k]],tolerance=1e-10)))
    for (k in c("test","bino","N","h"))
        stopifnot(isTRUE(all.equal(e$dens[[k]],cache$dens[[k]],tolerance=1e-10)))
    w <- subset(e$vet, abs(qob_minus_kw)<=.5)
    e$Z <- as.numeric(w$qob_minus_kw>0)
    e$D <- cbind(veteran=w$vet_wwko,owner=w$home_ownership)
    stopifnot(!anyNA(e$D),all(e$D %in% 0:1),length(e$Z)==4499L)
    e
}

# Integer counts are exact. We round only their ratio to double precision.
lottery_tail <- function(y,z) {
    N <- length(z)
    K <- sum(y)
    n <- sum(z)
    k <- sum(y*z)
    j <- seq.int(max(0,n+K-N),min(n,K))
    weights <- gmp::chooseZ(K,j)*gmp::chooseZ(N-K,n-j)
    den <- gmp::chooseZ(N,n)
    stopifnot(sum(weights)==den)
    score <- abs(N*j-n*K)
    observed <- abs(N*k-n*K)
    p <- as.numeric(gmp::as.bigq(sum(weights[score>=observed]),den))
    mass <- as.numeric(gmp::as.bigq(weights,den))
    stopifnot(max(abs(mass-dhyper(j,K,N-K,n)))<1e-12)
    # For each possible observed count use the entire weak upper tail, including ties.
    o <- order(score,decreasing=TRUE)
    prob <- cumsum(mass[o])[findInterval(-score,-score[o])]
    prob <- pmin(1,prob)
    stopifnot(abs(prob[j==k]-p)<1e-12)
    list(j=j,mass=mass,prob=prob,k=k,n=n,K=K,N=N,score=observed,
         summary=c(L=K-k,R=k,diff=(N*k-n*K)/(n*(N-n)),exact=p,
                   no_hits=(1-p)^999,exact_size=sum(mass[prob<=.05]),
                   mc_size=sum(mass*pbinom(49,999,prob)),
                   raw_zero=sum(mass*(1-prob)^999)))
}

lottery_checks <- function(e) {
    z <- e$Z
    d <- e$D
    tails <- lapply(1:2,function(i) lottery_tail(d[,i],z))
    names(tails) <- colnames(d)
    tab <- do.call(rbind,lapply(tails,"[[","summary"))
    set.seed(1)
    scores <- replicate(999,abs(length(z)*drop(crossprod(sample(z),d))-sum(z)*colSums(d)))
    count <- rowSums(scores>=vapply(tails,"[[",0,"score"))
    tab <- cbind(tab,count,raw=count/999,plus=(count+1)/1000)
    stopifnot(max(abs(tab[,"diff"]-c(e$fs_lr$obs.stat,e$itt_lr$obs.stat)))<1e-10,
              max(abs(tab[,"raw"]-c(e$fs_lr$p.value,e$itt_lr$p.value)))<1e-12)
    # Two groups, one instrument. HC1 applied to the IV residuals.
    ratio <- unname(tab[2,"diff"]/tab[1,"diff"])
    u <- d[,2]-ratio*d[,1]
    N <- length(z)
    var_diff <- function(u) sum((u-mean(u))^2)/length(u)^2
    se <- sqrt(N/(N-2)*sum(vapply(split(u,z),var_diff,0)))/abs(unname(tab[1,"diff"]))
    iv <- c(ratio=ratio,se=se,p=2*pnorm(-abs(ratio/se)))
    stopifnot(is.na(e$iv_lr$p.value),e$iv_lr$inference=="large-sample",
              abs(ratio-e$iv_lr$obs.stat)<1e-10,abs(iv["p"]-e$iv_lr$asy.pvalue)<1e-10)
    b <- e$dens$bino
    x <- e$vet$qob_minus_kw
    left <- vapply(b$LeftWindow,function(h) sum(x<0 & x>=-h),0)
    right <- vapply(b$RightWindow,function(h) sum(x>0 & x<=h),0)
    p <- pmin(1,2*pbinom(pmin(left,right),left+right,.5))
    stopifnot(all(b$LeftN==left),all(b$RightN==right),max(abs(b$pval-p))<1e-9,
              abs(e$dens$test$p_jk-2*pnorm(-abs(e$dens$test$t_jk)))<1e-10)
    list(tails=tails,tab=tab,iv=iv,
         windows=cbind(radius=b$LeftWindow,left,right,p),density=e$dens$test$p_jk)
}

# Conditional on n right-side labels, the least favorable assignment gives
# relative odds Gamma to failures and 1 to successes. Use log probabilities.
lottery_sensitivity <- function(tail) {
    j <- tail$j
    base <- lchoose(tail$K,j)+lchoose(tail$N-tail$K,tail$n-j)
    lower <- function(G) {
        log_w <- base+(tail$n-j)*log(G)
        prob <- exp(log_w-max(log_w))
        sum(prob[j<=tail$k])/sum(prob)
    }
    stopifnot(abs(lower(1)-sum(tail$mass[j<=tail$k]))<1e-12)
    G <- c(1,1.02,1.05,1.1,1.15,1.2)
    x <- uniroot(function(g) lower(g)-.025,c(1,2),tol=1e-12)$root
    stopifnot(abs(lower(x)-.025)<1e-9)
    c(setNames(vapply(G,lower,0),paste0("G",G)),threshold=x)
}

# Check against all four-of-eight assignments and all 2^8 endpoint odds vectors.
lottery_small <- function(G=1.2) {
    U <- combn(8,4,function(a) as.numeric(1:8 %in% a))
    H <- crossprod(U)
    score <- abs(8*H-16)
    P <- colMeans(score>=16)
    stopifnot(all(P==2/70))
    y <- U[,1]
    count <- H[,1]
    odds <- as.matrix(expand.grid(rep(list(c(1,G)),8)))
    weight <- exp(log(odds)%*%U)
    lower <- rowSums(weight[,count<=1])/rowSums(weight)
    critical <- G^(4-count)
    ref <- sum(critical[count<=1])/sum(critical)
    i <- which.max(lower)
    stopifnot(abs(max(lower)-ref)<1e-12,all(odds[i,]==ifelse(y==1,1,G)))
    c(balanced=1,selected=P[1],largest_lower=max(lower),formula=ref)
}
