# Oracle comparisons use names in the full DAG. Matrix indices always
# refer to the observed subset, in the order supplied to pcalg.
latent_book <- function() {
    suppressPackageStartupMessages(library(pcalg))
    set.seed(2025)
    g <- randomDAG(8,prob=.35,lB=.25,uB=1)
    graph::nodes(g) <- paste0("X",1:8)
    X <- rmvDAG(2000,g,errDist="normal")
    colnames(X) <- graph::nodes(g)
    O <- colnames(X)[-c(3,6)]
    D <- as(g,"matrix")
    stopifnot(all(D[,6]==0),identical(unname(which(D[6,]!=0)),7L))
    reduced <- graph::removeEdge("X6","X7",g)
    B <- solve(diag(8)-D)
    B0 <- solve(diag(8)-as(reduced,"matrix"))
    noise <- diag(8)
    noise[7,7] <- 1+D[6,7]^2
    err <- max(abs((crossprod(B)-crossprod(B0,noise%*%B0))[O,O]))
    stopifnot(err<1e-12)
    reduced <- graph::subGraph(setdiff(graph::nodes(g),"X6"),reduced)
    list(g=g,O=O,X=X[,O],reduced=reduced,err=err,var7=noise[7,7])
}

# Colombo et al. (2012), example 2, figure 3(a).
latent_example <- function(extra=FALSE) {
    f <- c("X3","X3","L1","L1","L2","L2","X2","X4")
    t <- c("X2","X4","X2","X1","X4","X5","X5","X1")
    if (extra) {
        f <- c(f,"L3","L3")
        t <- c(t,"X1","X5")
    }
    list(g=graph::ftM2graphNEL(cbind(f,t)),O=paste0("X",1:5))
}

latent_table <- function(d) {
    V <- seq_along(d$O)
    rows <- parallel::mclapply(combn(V,2,simplify=FALSE),function(ij) {
        other <- setdiff(V,ij)
        sets <- lapply(0:(2^length(other)-1),function(m)
            other[as.logical(intToBits(m)[seq_along(other)])])
        test <- function(g) vapply(sets,function(S)
            pcalg::dsep(d$O[ij[1]],d$O[ij[2]],d$O[S],g),logical(1))
        sep <- test(d$g)
        if (!is.null(d$reduced)) stopifnot(all(sep==test(d$reduced)))
        data.frame(x=d$O[ij[1]],y=d$O[ij[2]],
            given=vapply(sets,function(S) paste(d$O[S],collapse=" "),character(1)),
            sep=sep)
    },mc.cores=4L,mc.set.seed=FALSE)
    do.call(rbind,rows)
}

latent_search <- function(d,method,oracle,lookup) {
    O <- d$O
    calls <- list()
    suff <- if (oracle) list() else list(C=cor(d$X),n=nrow(d$X))
    test <- function(x,y,S,suffStat) {
        pair <- sort(c(x,y))
        truth <- unname(lookup[paste(O[pair[1]],O[pair[2]],paste(O[sort(S)],collapse=" "))])
        stopifnot(!is.na(truth))
        p <- if (oracle) as.numeric(truth) else pcalg::gaussCItest(x,y,S,suffStat)
        calls[[length(calls)+1L]] <<- data.frame(x=O[pair[1]],y=O[pair[2]],
            given=paste(O[sort(S)],collapse=" "),sep=truth,p=p)
        p
    }
    fit <- switch(method,
        initial=pcalg::skeleton(suff,test,alpha=.01,labels=O,method="stable"),
        FCI=pcalg::fci(suff,test,alpha=.01,labels=O),
        RFCI=pcalg::rfci(suff,test,alpha=.01,labels=O))
    A <- if (method=="initial") as(fit@graph,"matrix") else fit@amat
    list(A=A,log=do.call(rbind,calls),sepset=fit@sepset)
}

latent_run <- function(d,tab,oracle=TRUE) {
    lookup <- with(tab,setNames(sep,paste(x,y,given)))
    stopifnot(!anyDuplicated(names(lookup)))
    methods <- c("initial","FCI","RFCI")
    setNames(lapply(methods,function(m) latent_search(d,m,oracle,lookup)),methods)
}

latent_summary <- function(tab,runs) {
    target <- aggregate(sep~x+y,tab,any)
    do.call(rbind,lapply(names(runs),function(method) {
        z <- runs[[method]]
        edge <- z$A[cbind(match(target$x,rownames(z$A)),match(target$y,colnames(z$A)))]!=0
        data.frame(search=method,calls=nrow(z$log),wrong=sum((z$log$p>=.01)!=z$log$sep),
                   edges=sum(edge),extra=sum(edge & target$sep),missed=sum(!edge & !target$sep))
    }))
}

latent_check <- function() {
    book <- latent_book()
    t <- latent_table(book)
    exact <- latent_run(book,t)
    fit <- latent_run(book,t,FALSE)
    wrong <- function(z) subset(z$log,(p>=.01)!=sep)
    missed <- wrong(fit$FCI)
    stopifnot(nrow(t)==240L,sum(t$sep)==35L,nrow(missed)==3L,
              identical(wrong(fit$initial),missed),identical(wrong(fit$RFCI),missed),
              all(fit$FCI$A==fit$RFCI$A),all(exact$FCI$A==exact$RFCI$A))
    D <- as(book$g,"matrix")[book$O,book$O]!=0
    stopifnot(all((fit$FCI$A!=0)==(D|t(D))),all(exact$FCI$A[D|t(D)]!=0))
    gaps <- exact$FCI$A!=0 & fit$FCI$A==0
    stopifnot(sum(gaps)==6L,all(gaps[cbind(missed$x,missed$y)]))
    both <- fit$FCI$A==2 & t(fit$FCI$A)==2
    stopifnot(sum(both)==4L,both["X4","X5"],both["X4","X7"])
    small <- latent_example()
    s <- latent_table(small)
    alt <- latent_example(TRUE)
    a <- latent_table(alt)
    first <- latent_run(small,s)
    second <- latent_run(alt,a)
    distinguishing <- subset(s,s$sep!=a$sep)
    stopifnot(nrow(s)==80L,nrow(distinguishing)==1L,
              with(distinguishing,x=="X1" & y=="X5" & given=="X2 X3 X4" & sep),
              all(first$RFCI$A==second$RFCI$A),all(first$RFCI$A==second$FCI$A),
              identical(first$RFCI$log,second$RFCI$log),
              first$RFCI$A["X1","X5"]==2,first$RFCI$A["X5","X1"]==2,
              first$FCI$A["X1","X5"]==0)
    tab <- rbind(latent_summary(t,exact),latent_summary(t,fit),
                 latent_summary(s,first),latent_summary(a,second))
    stopifnot(all(tab$extra==c(rep(0,6),1,0,1,0,0,0)),all(tab$missed==rep(c(0,3,0,0),each=3)))
    list(table=data.frame(input=rep(c("Book oracle","Book sample","Example 2","Extra root"),
               each=3),tab),missed=missed,var7=book$var7,err=book$err)
}
