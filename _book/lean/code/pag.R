# Row-major ordered pairs, then the binary mask of the conditioning set.
pag_bits <- function(O,tab) {
    n <- length(O)
    i <- match(tab$x,O)-1L
    j <- match(tab$y,O)-1L
    sets <- strsplit(tab$given," ",fixed=TRUE)
    m <- vapply(sets,function(s) sum(2^(match(s,O)-1L)),numeric(1))
    k <- function(i,j) (i*n+j)*2^n+m+1L
    stopifnot(nrow(tab)==choose(n,2)*2^(n-2),!anyDuplicated(k(i,j)))
    bits <- integer(n*n*2^n)
    bits[k(i,j)] <- bits[k(j,i)] <- as.integer(tab$sep)
    paste0(bits,collapse="")
}

# Independent reference calculation. Enumerate the three orientations
# per edge, then trace simple paths with the collider activation rule.
pag_reference <- function(O,tab,workers=4L) {
    n <- length(O)
    V <- seq_len(n)
    k <- function(i,j) i+(j-1L)*n  # pcalg mark at j
    pairs <- aggregate(sep~x+y,tab,any)
    E <- matrix(FALSE,n,n)
    E[cbind(match(pairs$x,O),match(pairs$y,O))] <- !pairs$sep
    E <- E | t(E)
    adj <- which(E & upper.tri(E),arr.ind=TRUE)
    M <- matrix(0L,3^nrow(adj),n*n)
    idx <- seq_len(nrow(M))-1L
    for (r in seq_len(nrow(adj))) {
        i <- adj[r,1]; j <- adj[r,2]
        digit <- idx%/%(3^(r-1L))%%3L
        M[,k(i,j)] <- 2L+as.integer(digit==1L)
        M[,k(j,i)] <- 2L+as.integer(digit==2L)
    }
    atSource <- M[,as.vector(t(matrix(seq_len(n*n),n,n)))]
    reach <- atSource==3L
    for (b in V) for (i in V) for (j in V)
        reach[,k(i,j)] <- reach[,k(i,j)] | (reach[,k(i,b)] & reach[,k(b,j)])
    # A directed cycle would put a head at an ancestor too.
    ok <- rowSums(reach & (atSource==2L))==0L
    stopifnot(!any(reach[ok,k(V,V)]))
    M <- M[ok,,drop=FALSE]
    reach <- reach[ok,,drop=FALSE]
    for (i in V) reach[,k(i,i)] <- TRUE
    paths <- function(path,y) {
        i <- tail(path,1L)
        if (i==y) return(list(path))
        unlist(lapply(setdiff(which(E[i,]),path),
                      function(j) paths(c(path,j),y)),recursive=FALSE)
    }
    gap <- subset(pairs,sep)
    verify <- function(r) {
        i <- match(gap$x[r],O); j <- match(gap$y[r],O)
        tests <- tab[tab$x==O[i] & tab$y==O[j],]
        routes <- paths(i,j)
        keep <- rep(TRUE,nrow(M))
        for (s in seq_len(nrow(tests))) {
            S <- match(strsplit(tests$given[s]," ",fixed=TRUE)[[1]],O)
            connected <- rep(FALSE,nrow(M))
            for (p in routes) {
                active <- rep(TRUE,nrow(M))
                for (h in 2:(length(p)-1L)) {
                    b <- p[h]
                    col <- M[,k(p[h-1L],b)]==2L & M[,k(p[h+1L],b)]==2L
                    hit <- rowSums(reach[,k(b,S),drop=FALSE])>0L
                    active <- active & ((col & hit) | (!col & !(b %in% S)))
                }
                connected <- connected | active
            }
            keep <- keep & (connected!=tests$sep[s])
        }
        keep
    }
    ans <- parallel::mclapply(seq_len(nrow(gap)),verify,mc.cores=workers,mc.set.seed=FALSE)
    keep <- Reduce("&",ans,init=rep(TRUE,nrow(M)))
    list(total=length(ok),ancestral=sum(ok),
         keys=sort(apply(M[keep,,drop=FALSE],1L,paste0,collapse="")))
}

pag_fci <- function(O,tab,selectionBias) {
    lookup <- with(tab,setNames(sep,paste(x,y,given)))
    test <- function(x,y,S,suffStat) {
        ij <- sort(c(x,y))
        sep <- lookup[paste(O[ij[1]],O[ij[2]],paste(O[sort(S)],collapse=" "))]
        stopifnot(length(sep)==1L,!is.na(sep))
        as.numeric(sep)
    }
    pcalg::fci(list(),test,labels=O,alpha=.01,selectionBias=selectionBias)@amat
}

pag_lean <- function(O,tab,root) {
    input <- tempfile()
    on.exit(unlink(input))
    cat(pag_bits(O,tab),file=input)
    exe <- file.path(root,".lake","build","bin","pag")
    lines <- system2(exe,c(length(O),input),stdout=TRUE)
    stopifnot(is.null(attr(lines,"status")),length(lines)>1L,
              all(nchar(lines)==length(O)^2),all(grepl("^[0123]+$",lines)))
    list(pag=matrix(as.integer(strsplit(lines[1],"")[[1]]),length(O),length(O),
                    dimnames=list(O,O)),keys=sort(lines[-1]))
}

pag_matrix <- function(O,keys) {
    model <- do.call(rbind,strsplit(keys,""))
    mark <- apply(model,2L,function(x) if (length(unique(x))==1L) as.integer(x[1]) else 1L)
    matrix(mark,length(O),length(O),dimnames=list(O,O))
}

pag_run <- function(d,root=".") {
    O <- d$O
    tab <- latent_table(d)
    reference <- pag_reference(O,tab)
    lean <- pag_lean(O,tab,root)
    stopifnot(!anyDuplicated(lean$keys),identical(reference$keys,lean$keys),
              all(pag_matrix(O,lean$keys)==lean$pag))
    default <- pag_fci(O,tab,TRUE)
    restricted <- pag_fci(O,tab,FALSE)
    stopifnot(all(lean$pag==default),all(lean$pag==restricted))
    list(counts=c(orientations=reference$total,ancestral=reference$ancestral,
                  equivalent=length(lean$keys),circles=sum(lean$pag==1L),
                  heads=sum(lean$pag==2L),tails=sum(lean$pag==3L)),
         A=lean$pag,keys=lean$keys)
}

pag_edge <- function(result,x,y) {
    i <- match(x,rownames(result$A)); j <- match(y,rownames(result$A))
    n <- nrow(result$A)
    M <- do.call(rbind,strsplit(result$keys,""))
    atY <- M[,i+(j-1)*n]; atX <- M[,j+(i-1)*n]
    counts <- c(sum(atX=="3"),sum(atY=="3"),sum(atX=="2"&atY=="2"))
    stopifnot(sum(counts)==nrow(M))
    data.frame(pair=paste(x,y,sep=" and "),forward=counts[1],
               reverse=counts[2],bidirected=counts[3])
}

# For an adjacency, an earlier-to-later order rules out a tail at the
# later endpoint. Ancestrality already excludes all alternative directed
# paths back from a vertex with an arrowhead.
pag_order <- function(result,early,late) {
    i <- match(early,rownames(result$A))
    j <- match(late,rownames(result$A))
    stopifnot(result$A[i,j]!=0)
    idx <- i+(j-1L)*nrow(result$A)
    keys <- result$keys[substr(result$keys,idx,idx)=="2"]
    stopifnot(length(keys)>0)
    list(keys=keys,A=pag_matrix(rownames(result$A),keys))
}

pag_audit <- function(root=".") {
    d <- latent_book()
    book <- pag_run(d,root)
    small <- pag_run(latent_example(),root)
    ord <- pag_order(book,"X2","X4")
    last <- pag_order(book,"X7","X8")
    stopifnot(length(book$keys)==722L,length(small$keys)==3L,
              length(ord$keys)==196L,length(last$keys)==532L,
              ord$A["X2","X4"]==2,ord$A["X4","X2"]==1,
              all(ord$A["X4",c("X5","X7","X8")]==2),
              all(ord$A[c("X5","X7","X8"),"X4"]==3),
              last$A["X7","X8"]==2,last$A["X8","X7"]==1)
    list(totals=rbind(Book=book$counts,Example2=small$counts),
         marks=book$A,ordered=ord$A,
         edges=rbind(pag_edge(book,"X2","X4"),pag_edge(book,"X1","X7"),
                     pag_edge(book,"X4","X7"),pag_edge(book,"X7","X8")),
         last=pag_edge(last,"X7","X8"))
}
