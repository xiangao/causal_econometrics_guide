# Read a row-major matrix of i -> j bits. All matrices in a call have
# the same dimensions. Compare with the checked Lean fixed point.
pc_bits <- function(x) do.call(paste0,as.data.frame(1L*x))
pc_lean <- function(x,n,root) {
    old <- setwd(root)
    on.exit(setwd(old))
    path <- tempfile()
    on.exit(unlink(path),add=TRUE)
    writeLines(pc_bits(x),path)
    out <- system2("lake",c("env","lean","-j2","--run","code/pc_orientation.lean",n,path),
                   stdout=TRUE)
    stopifnot(is.null(attr(out,"status")),length(out)==nrow(x),all(nchar(out)==n*n),
              all(grepl("^[01]+$",out)))
    out
}

pc_classes <- function(root=".") {
    n <- 5L
    V <- seq_len(n)
    pairs <- combn(V,2)
    total <- 3^ncol(pairs)
    e <- function(i,j) (i-1L)*n+j
    adj <- matrix(FALSE,total,n*n)
    # Each unordered pair is absent, forward or backward.
    for (k in seq_len(ncol(pairs))) {
        i <- pairs[1,k]; j <- pairs[2,k]
        digit <- (seq_len(total)-1L) %/% 3^(k-1L) %% 3L
        adj[,e(i,j)] <- digit==1L
        adj[,e(j,i)] <- digit==2L
    }
    reach <- adj
    for (k in V) for (i in V) for (j in V)
        reach[,e(i,j)] <- reach[,e(i,j)] | (reach[,e(i,k)] & reach[,e(k,j)])
    adj <- adj[rowSums(reach[,e(V,V)])==0,,drop=FALSE]
    link <- function(i,j) adj[,e(i,j)] | adj[,e(j,i)]
    # The ten skeleton bits and thirty unshielded collider bits.
    keys <- matrix(FALSE,nrow(adj),40L)
    triangle <- rep(FALSE,nrow(adj))
    p <- 10L
    for (k in seq_len(ncol(pairs))) {
        i <- pairs[1,k]; j <- pairs[2,k]
        keys[,k] <- link(i,j)
        for (z in setdiff(V,c(i,j))) {
            p <- p+1L
            keys[,p] <- !link(i,j) & adj[,e(i,z)] & adj[,e(j,z)]
            triangle <- triangle | (link(i,j) & link(i,z) & link(j,z))
        }
    }
    key <- drop(keys %*% 2^(0:39))
    rep_row <- !duplicated(key)
    group <- match(key,key[rep_row])
    count <- tabulate(group)
    same <- rowsum(1L*adj,group,reorder=FALSE)==count
    # No member with the reverse arrow is allowed for a forced direction.
    expected <- pc_bits(same)
    computed <- pc_lean(adj[rep_row,],n,root)
    stopifnot(length(unique(key))==nrow(same),nrow(adj)==29281L,
              identical(unname(computed),unname(expected)))
    c(graphs=total,acyclic=nrow(adj),classes=length(count),
      triangles=sum(triangle[rep_row]),forced=sum(same),maximum_size=max(count),
      discrepancies=sum(expected!=computed))
}

pc_seeded <- function(root=".") {
    set.seed(2025)
    g <- pcalg::randomDAG(8,prob=.35,lB=.25,uB=1)
    adj <- as(g,"matrix")!=0
    expected <- matrix(FALSE,8,8)
    expected[cbind(c(1,1,1,2,3,3,4,4,5,6,7),c(5,8,3,4,7,8,5,7,7,7,8))] <- TRUE
    stopifnot(all(adj==expected))
    raw <- pc_lean(matrix(as.vector(t(adj)),1),8,root)
    forced <- matrix(strsplit(raw,"")[[1]]=="1",8,8,byrow=TRUE)
    expected[cbind(c(1,2),c(3,4))] <- FALSE
    stopifnot(all(forced==expected))
    ij <- which(adj,arr.ind=TRUE)
    data.frame(from=ij[,1],to=ij[,2],forced=forced[ij],row.names=NULL)
}

# Exact answers for all distinct endpoints outside the conditioning set.
# The fitted search may leave this menu after any incorrect decision.
pc_oracle <- function(root=".") {
    set.seed(2025)
    g <- pcalg::randomDAG(8,prob=.35,lB=.25,uB=1)
    d <- as(g,"matrix")!=0
    stopifnot(max(colSums(d))==4)
    V <- 1:8
    pairs <- combn(V,2)
    sets <- lapply(0:255,function(mask) V[as.logical(intToBits(mask)[V])])
    names <- graph::nodes(g)
    ans <- parallel::mclapply(seq_len(ncol(pairs)),function(b) {
        i <- pairs[1,b]; j <- pairs[2,b]
        vapply(sets,function(s) {
            if (i %in% s || j %in% s) return(FALSE)
            pcalg::dsep(names[i],names[j],names[s],g)
        },logical(1))
    },mc.cores=4L,mc.set.seed=FALSE)
    truth <- array(FALSE,c(256,8,8))
    for (b in seq_along(ans)) {
        i <- pairs[1,b]; j <- pairs[2,b]
        truth[,i,j] <- truth[,j,i] <- ans[[b]]
    }
    old <- setwd(root)
    on.exit(setwd(old))
    path <- tempfile()
    on.exit(unlink(path),add=TRUE)
    cat(paste0(1L*truth,collapse=""),file=path)
    res <- system2("lake",c("env","lean","-j2","--run","code/pc_stable.lean",path),stdout=TRUE)
    stopifnot(is.null(attr(res,"status")),length(res)==2)
    check <- d
    check[cbind(c(1,2),c(3,4))] <- FALSE
    stopifnot(res[1]==pc_bits(matrix(as.vector(t(d|t(d))),1)),
              res[2]==pc_bits(matrix(as.vector(t(check)),1)))
    # Count unordered comparisons eligible at the start of each level.
    adj <- outer(V,V,"!=")
    sizes <- lengths(sets)
    tab <- matrix(0,5,4,dimnames=list(0:4,c("pairs","eligible","separating","removed")))
    for (k in 0:4) {
        updated <- adj
        for (b in seq_len(ncol(pairs))) {
            i <- pairs[1,b]; j <- pairs[2,b]
            if (!adj[i,j]) next
            ids <- which(sizes==k & vapply(sets,function(s)
                !(i %in% s || j %in% s) && (all(adj[i,s]) || all(adj[j,s])),logical(1)))
            sep <- sum(truth[ids,i,j])
            if (sep>0) updated[i,j] <- updated[j,i] <- FALSE
            tab[k+1,] <- tab[k+1,]+c(1,length(ids),sep,sep>0)
        }
        adj <- updated
    }
    stopifnot(all(adj==(d|t(d))))
    tab
}
