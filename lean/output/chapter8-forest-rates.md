We check whether the treatment predictions in `doubleml2` have the form
used in the Lean proof. We reproduce the chapter's 1,000 subjects from
`npcausal2`. The first two covariates are independent fair binary draws.
The next two are independent uniforms on \[0,4\] and \[0,5\], rounded to
thousandths. The treatment and both potential outcomes are conditionally
independent Bernoulli draws with the logistic probabilities below.
Treatment raises the log odds of the outcome by one. We observe the
outcome for the assigned arm.

## Training and validation

How can we tell we got the same fits when we don’t have the predictions
in the book cache? We can check the saved score components. We kept the
models and predictions for all five original folds this time.

``` r
root <- path.expand("~/projects/books/causal_econometrics_guide")
src <- readLines(file.path(root, "nonparametric.qmd"))
chunk <- function(label) {
  begin <- grep(paste0("^```[{]r ",label,"[,}]"),src)
  stopifnot(length(begin)==1L)
  end <- min(which(seq_along(src)>begin & src=="```"))
  parse(text=src[(begin+1):(end-1)])
}
invisible(capture.output(eval(chunk("npcausal2"))))
truth <- function(w1,w2,w3,w4) {
  p <- plogis(-.4+.2*w2+.15*w3+(.2+.15*w2)*w4)
  b <- -1-.1*w1+.3*w2+.25*w3+(.2+.15*w2)*w4
  list(p=p,m=plogis(b),g=plogis(b+1))
}
stopifnot(n==1000,mean(A)==.639)
Sys.setenv(R_RANGER_NUM_THREADS=1, OMP_NUM_THREADS=1, OPENBLAS_NUM_THREADS=1)
invisible(capture.output(eval(chunk("doubleml1"))))
code <- chunk("doubleml2")
where <- which(vapply(code,identical,logical(1),quote(obj_dml_plr$fit())))
stopifnot(length(where)==1)
code[[where]] <- quote(obj_dml_plr$fit(store_predictions=TRUE,store_models=TRUE))
invisible(capture.output(eval(code)))
cache <- Sys.glob(file.path(root,"nonparametric_cache/html/doubleml2_*.rdx"))
stopifnot(length(cache)==1)
old <- new.env()
invisible(lazyLoad(sub("[.]rdx$","",cache),old))
fit <- obj_dml_plr
q <- as.numeric(fit$predictions$ml_m)
f <- as.numeric(fit$predictions$ml_l)
stored <- old$obj_dml_plr
stopifnot(identical(fit$smpls,stored$smpls),fit$n_rep==1,fit$n_folds==5,
          max(abs((A-q)^2+stored$psi_a))<1e-12,
          max(abs((A-q)*(Y-f)-stored$psi_b))<1e-12)
models <- lapply(fit$models$ml_m$A[[1]],function(s) s$model$model)
test <- fit$smpls[[1]]$test_ids
stopifnot(length(models)==5,all(lengths(test)==200),
          identical(sort(unlist(test,use.names=FALSE)),seq_len(n)))
print(vapply(c("DoubleML","mlr3learners","ranger"),
             function(p) as.character(packageVersion(p)), character(1)))
```

    ##     DoubleML mlr3learners       ranger
    ##      "1.0.2"     "0.15.1"     "0.18.0"

## The grid

We fix $w_1=0$ and $w_2=1$. We take every tenth interior grid point from
1 to 3.56 on both remaining axes. Write $D$ for the mixed difference
across a cell. An average of 500 trees of depth at most five has at most
16,000 leaf rectangles on this slice. Each rectangle can affect $D$ on
at most four cells. This leaves at least 1,536 cells with zero mixed
difference. The true mixed differences are strictly negative. If the
forest has zero mixed difference on a cell, some corner has absolute
error at least one fourth of the absolute mixed difference in the truth.

``` r
v <- (1000+10*(0:256))/1000
grid <- expand.grid(w1=0,w2=1,w3=v,w4=v)
mixed <- function(p) {
  m <- matrix(p,257,257)
  m[-1,-1]-m[-1,-257]-m[-257,-1]+m[-257,-257]
}
p <- with(grid,truth(w1,w2,w3,w4)$p)
dp <- mixed(p)
eps <- min(-dp)/4
mass <- .5*.5/4000/5000
stopifnot(all(dp<0),length(dp)==65536,500*2^5*4==64000)
print(c(min_D=min(dp),max_D=max(dp),corner_error=eps,
        single_atom_mse=mass*eps^2))
```

    ##           min_D           max_D    corner_error single_atom_mse
    ##   -5.051812e-07   -1.925762e-07    4.814404e-08    2.897311e-23

We used just one corner of one cell to approximate the lower bound in
the proof in the last entry. We wouldn’t take this as an estimate of how
far off a typical fit is.

## Inspecting the trees

Start at the top of a tree in a given fold. Look up which variable we
split on and where. For equality go left. Keep going until we can read
off a prediction. We checked every node even if nobody we left out got
there. We averaged the leaf predictions and checked against every
held-out treatment prediction. For an illustration of the structural
bound we counted fitted differences on the grid above a numerical
tolerance. In the proof we have exact arithmetic.

``` r
inspect <- function(k) {
  m <- models[[k]]
  forest <- m$forest
  stopifnot(m$num.trees==500,forest$treetype=="Regression",
            all(forest$is.ordered),
            identical(forest$independent.variable.names,names(W)))
  ii <- test[[k]]
  X <- as.matrix(W[ii,])
  trace_tree <- function(t) {
    nodes <- ranger::treeInfo(m,t)
    stopifnot(all(nodes$nodeID==seq_len(nrow(nodes))-1L))
    depth <- rep(NA_integer_,nrow(nodes))
    pred <- rep(NA_real_,nrow(X))
    visit <- function(i,rows,d) {
      stopifnot(is.na(depth[i]),d<=5)
      depth[i] <<- d
      if(nodes$terminal[i]) {
        pred[rows] <<- nodes$prediction[i]
      } else {
        go <- X[rows,nodes$splitvarName[i]] <= nodes$splitval[i]
        visit(nodes$leftChild[i]+1L,rows[go],d+1L)
        visit(nodes$rightChild[i]+1L,rows[!go],d+1L)
      }
    }
    visit(1L,seq_len(nrow(X)),0L)
    stopifnot(!anyNA(depth),all(pred>=0 & pred<=1))
    c(depth=max(depth),leaves=sum(nodes$terminal),pred)
  }
  a <- vapply(seq_len(500),trace_tree,numeric(length(ii)+2))
  err <- max(abs(rowMeans(a[-(1:2),])-q[ii]))
  g <- predict(m,data=grid,num.threads=1)$predictions
  active <- sum(abs(mixed(g))>1e-12)
  stopifnot(err<1e-12,max(a[2,])<=32,active<=4*sum(a[2,]),
            max(abs(g-p))>=eps)
  c(trees=ncol(a),depth=max(a[1,]),leaves=sum(a[2,]),
    max_leaves=max(a[2,]),max_error=err,active=active,
    grid_rmse=sqrt(mean((g-p)^2)))
}
results <- parallel::mclapply(seq_along(models),inspect,mc.cores=5)
stopifnot(all(vapply(results,is.numeric,logical(1))))
print(do.call(rbind,results),digits=6)
```

    ##      trees depth leaves max_leaves   max_error active grid_rmse
    ## [1,]   500     5  12139         31 1.22125e-15   1139 0.0560681
    ## [2,]   500     5  12470         32 7.77156e-16   1306 0.0646155
    ## [3,]   500     5  11780         31 1.11022e-15   1253 0.0519382
    ## [4,]   500     5  12116         32 1.33227e-15   1241 0.0705479
    ## [5,]   500     5  11938         32 9.99201e-16   1432 0.0774971

Here `max_error` compares the two evaluations of the fitted forest. The
last column compares the fitted forest with the true propensity on the
selected grid. The grid is a small subset of the population. Neither
this check nor the lower bound determines the interval coverage when
both regressions are estimated.
