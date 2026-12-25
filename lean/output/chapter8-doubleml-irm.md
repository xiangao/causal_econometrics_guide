We check the pooled ATE estimate, its standard error and the treatment
forests in `doubleml-irm`. We use the chapter's 1,000 independent
observations. The first two covariates are independent fair binary
draws. We draw the other two independently and uniformly on \[0,4\] and
\[0,5\] and round to thousandths. Conditional on the covariates we draw
treatment and the two potential outcomes independently as Bernoulli
variables. Their logistic probabilities are $p$, $m$ and $g$ below.
Treatment adds one to the log odds of the outcome. We observe the
outcome in the assigned arm.

## Replay

I asked for the models and predictions too. Then I checked the split,
the pieces of the score, the fitted scores, the coefficient and its
standard error against what I had saved.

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
library(mlr3);library(mlr3learners);lgr::get_logger("mlr3")$set_threshold("warn")
code <- chunk("doubleml-irm")
where <- which(vapply(code,identical,logical(1),quote(obj_dml_irm$fit())))
stopifnot(length(where)==1)
code[[where]] <- quote(obj_dml_irm$fit(store_predictions=TRUE,store_models=TRUE))
invisible(capture.output(eval(code)))
cache <- Sys.glob(file.path(root,"nonparametric_cache/html/doubleml-irm_*.rdx"))
stopifnot(length(cache)==1)
old <- new.env()
invisible(lazyLoad(sub("[.]rdx$","",cache),old))
fit <- obj_dml_irm
saved <- old$obj_dml_irm
stopifnot(fit$score=="ATE",fit$dml_procedure=="dml2",
          fit$trimming_rule=="truncate",fit$trimming_threshold==.01,
          fit$n_folds==5,fit$n_rep==1,identical(fit$smpls,saved$smpls))
for (key in c("psi_a","psi_b","psi","coef","se")) {
  stopifnot(!is.null(fit[[key]]),identical(fit[[key]],saved[[key]]))
}
print(vapply(c("DoubleML","mlr3learners","ranger"),
             function(p) as.character(packageVersion(p)),character(1)))
```

    ##     DoubleML mlr3learners       ranger
    ##      "1.0.2"     "0.15.1"     "0.18.0"

``` r
pr <- lapply(fit$predictions,as.numeric)
q <- pr$ml_m
f <- pr$ml_g0
g <- pr$ml_g1
stopifnot(all(lengths(pr)==n),all(unlist(pr)>=0 & unlist(pr)<=1))
print(sapply(pr,range))
```

    ##          ml_g0     ml_g1      ml_m
    ## [1,] 0.1411777 0.3440461 0.1722765
    ## [2,] 0.9192962 0.9604757 0.8892314

## Pooled equation and interval

The derivative of every score with respect to the ATE is $-1$. The
pooled solution is the mean of the intercepts. We divide the sum of
squared centered scores by $n$ for the variance of the influence
function. We divide once more by $n$ for the variance of the estimate.

``` r
clip <- function(x) pmax(.01,pmin(.99,x))
score <- function(x) g-f+A*(Y-g)/clip(x)-(1-A)*(Y-f)/(1-clip(x))
b <- score(q)
theta <- mean(b)
psi <- b-theta
se <- sqrt(mean(psi^2)/n)
ci <- theta+c(-1,1)*qnorm(.975)*se
stopifnot(all(fit$psi_a==-1),max(abs(b-as.numeric(fit$psi_b)))<1e-12,
          max(abs(psi-as.numeric(fit$psi)))<1e-12,
          abs(theta-fit$coef)<1e-12,abs(se-fit$se)<1e-12,
          max(abs(ci-as.numeric(as.matrix(fit$confint()))))<1e-12)
print(c(changed=sum(q!=clip(q)),estimate=theta,se=se,lower=ci[1],upper=ci[2]))
```

    ##    changed   estimate         se      lower      upper
    ## 0.00000000 0.18111321 0.03379248 0.11488117 0.24734524

How do I know what happens when I get a predicted probability of zero? I
never even got to the cutoff on either side. I made up some
probabilities including zero and one and called the same score method
leaving both regression predictions, the outcomes and treatment alone. I
also tried the squared error inequality since I know the true
propensity.

``` r
probe <- rep_len(c(0,.005,.01,.4,.99,.995,1),n)
check <- fit$.__enclos_env__$private$score_elements(Y,A,f,g,probe,fit$smpls[[1]])
p <- truth(w1,w2,w3,w4)$p
stopifnot(all(check$psi_a==-1),length(check$psi_b)==n,all(.01<=p & p<=.99),
          max(abs(check$psi_b-score(probe)))<1e-12,
          all((p-clip(probe))^2+(probe-clip(probe))^2<=(p-probe)^2+1e-14))
print(c(rows=length(check$psi_b),changed=sum(probe!=clip(probe)),
        max_error=max(abs(check$psi_b-score(probe)))))
```

    ##      rows   changed max_error
    ##      1000       571         0

## Training samples

I counted how many observations went into each forest. I should have
everybody outside the fold or just the indicated arm there. I predicted
the probability of a one again in each validation sample.

``` r
models <- lapply(fit$models,function(ms) lapply(ms$A[[1]],function(s) s$model))
test <- fit$smpls[[1]]$test_ids
train <- fit$smpls[[1]]$train_ids
stopifnot(all(lengths(test)==200),all(lengths(models)==5),
          identical(sort(unlist(test,use.names=FALSE)),seq_len(n)))
sizes <- sapply(names(models),function(key) {
  vapply(seq_along(test),function(k) {
    ii <- test[[k]]
    tr <- train[[k]]
    stopifnot(identical(sort(tr),setdiff(seq_len(n),ii)))
    ids <- switch(key,ml_m=tr,ml_g0=tr[A[tr]==0],ml_g1=tr[A[tr]==1])
    m <- models[[key]][[k]]
    stopifnot(m$num.samples==length(ids),m$num.trees==500,m$max.depth==5,
              m$min.node.size==2,m$treetype=="Probability estimation")
    yhat <- predict(m,data=W[ii,],num.threads=1)$predictions[,"1"]
    stopifnot(max(abs(pr[[key]][ii]-yhat))<1e-12)
    length(ids)
  },integer(1))
})
print(sizes)
```

    ##      ml_g0 ml_g1 ml_m
    ## [1,]   285   515  800
    ## [2,]   293   507  800
    ## [3,]   286   514  800
    ## [4,]   292   508  800
    ## [5,]   288   512  800

## Treatment forests

What if I land exactly at a split? I went left for equality at each
numeric split. I visited both children even when one got nobody I had
left out. I got back every held-out probability from the class
probabilities at the leaves.

``` r
models <- models$ml_m
inspect <- function(k) {
  m <- models[[k]]
  forest <- m$forest
  stopifnot(m$num.trees==500,forest$treetype=="Probability estimation",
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
        stopifnot(nodes$pred.1[i]>=0,nodes$pred.1[i]<=1)
        pred[rows] <<- nodes$pred.1[i]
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
  stopifnot(err<1e-12,max(a[2,])<=32)
  c(trees=ncol(a),depth=max(a[1,]),leaves=sum(a[2,]),
    max_leaves=max(a[2,]),max_error=err)
}
results <- parallel::mclapply(seq_along(models),inspect,mc.cores=5)
stopifnot(all(vapply(results,is.numeric,logical(1))))
print(do.call(rbind,results),digits=6)
```

    ##      trees depth leaves max_leaves   max_error
    ## [1,]   500     5  12199         32 1.33227e-15
    ## [2,]   500     5  12037         31 1.22125e-15
    ## [3,]   500     5  11638         31 1.22125e-15
    ## [4,]   500     5  12161         31 8.88178e-16
    ## [5,]   500     5  12070         32 9.99201e-16

The last column measures agreement with the package. The positive
population error bound in `forestFloor` uses the same 257 by 257 grid as
the partialling-out proof. Each true propensity there lies between 0.02
and 0.98. If clipping changes a prediction on this grid, its absolute
error after clipping is at least 0.01. At every other grid point its
error stays the same. The lower bound rules out a vanishing treatment
prediction error at fixed forest size. It does not determine coverage.
