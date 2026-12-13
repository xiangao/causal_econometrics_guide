# R book, Chapter 14. Keep the original draws, folds and learners.
rich_book <- function(book = "~/projects/books/causal_econometrics_guide") {
    lines <- readLines(file.path(book, "iv-rdd.qmd"), warn = FALSE)
    e <- new.env(parent = globalenv())
    data.table::setDTthreads(1)
    options(ranger.num.threads = 1)
    for (label in paste0("tsls-late-", c("dgp", "estimators", "reset"))) {
        start <- which(startsWith(lines, paste0("```{r ", label, ",")))
        stopifnot(length(start) == 1L)
        end <- min(which(seq_along(lines) > start & lines == "```"))
        src <- lines[(start+1L):(end-1L)]
        src <- sub("dml_pliv$fit()", "dml_pliv$fit(store_predictions = TRUE, store_models = TRUE)",
                   src, fixed = TRUE)
        invisible(capture.output(eval(parse(text = src), envir = e)))
    }
    cache <- Sys.glob(file.path(path.expand(book), "iv-rdd_cache/html/tsls-late-estimators_*.rdb"))
    stopifnot(length(cache) == 1)
    stored <- new.env()
    lazyLoad(sub("[.]rdb$", "", cache), envir = stored)
    stopifnot(isTRUE(all.equal(e$results, stored$results, tolerance = 1e-9)))
    e
}

# Conditional means, conditional complier share and instrument variance.
rich_design <- function(n, x = -1+(2*seq_len(n)-1)/n) {
    p <- plogis(0.3+x+2*sin(2.5*pi*x))
    a <- plogis(-1.6+x)
    c <- pmin(plogis(-0.4+x)+0.2, 0.95)-a
    tau <- 0.5+1.5*x
    w <- a+p*c
    y <- 1+2*x+0.8*x^2+w*tau
    data.frame(x,p,a,c,tau,w,y,v = p*(1-p))
}

rich_targets <- function(n) {
    d <- rich_design(n)
    with(d, {
        q <- list(Wald = mean(p), Linear = fitted(lm(p ~ x)),
                  Polynomial = fitted(lm(p ~ poly(x,7))), Rich = p)
        t(vapply(q, function(f) {
            error <- p-f
            stage <- mean(v*c+error*w)
            slope <- mean(v*c*tau+error*y)/stage
            # Directly integrate over both assignment arms.
            arm <- function(lo,hi) mean(p*(1-f)*hi-(1-p)*f*lo)
            base <- y-w*tau
            direct <- arm(base+a*tau,base+(a+c)*tau)/arm(a,a+c)
            witness <- arm(error>0,error>0)/stage
            sharp <- mean(abs(error))/(2*abs(stage))
            stopifnot(abs(slope-direct)<1e-11, abs(abs(witness)-sharp)<1e-11,
                      abs(mean(error))<1e-11, abs(mean(f*error))<1e-11)
            c(IV = slope, Stage = stage, RMSE = sqrt(mean(error^2)),
              Positive_AT = mean(pmax(error,0)*a)/stage,
              Negative_AT = mean(pmin(error,0)*a)/stage,
              Null_bound = sharp)
        }, numeric(6)))
    })
}

rich_scores <- function(e) {
    m <- e$dml_pliv
    pred <- lapply(m$predictions, as.numeric)
    y <- e$Y-pred$ml_l
    z <- e$Z-pred$ml_m
    w <- e$W-pred$ml_r
    b <- sum(z*y)/sum(z*w)
    se <- sqrt(sum((z*(y-w*b))^2))/abs(sum(z*w))
    x <- e$X
    ratio <- function(s) sum(s*e$Y)/sum(s*e$W)
    stopifnot(abs(b-e$b_pliv)<1e-10, abs(se-e$se_pliv)<1e-10,
              abs(ratio(resid(lm(e$Z ~ x)))-e$b_lin)<1e-10,
              abs(ratio(resid(lm(e$Z ~ poly(x,7))))-e$b_poly)<1e-10)
    # Equation 8 with true, correctly specified and forest propensities.
    ipsw <- function(q) {
        p <- pmax(0.01, pmin(0.99, q))
        s <- e$Z/p-(1-e$Z)/(1-p)
        c(Estimate = ratio(s), Stage = mean(s*e$W), Clipped = sum(q!=p),
          RMSE = sqrt(mean((p-e$pZ_true)^2)))
    }
    logit <- fitted(glm(e$Z ~ x+sin(2.5*pi*x), family=binomial()))
    rbind(True = ipsw(e$pZ_true), Logit = ipsw(logit), Forest = ipsw(pred$ml_m))
}

# Gauss-Legendre integration for X uniform on [-1,1]. Put a boundary
# at every fitted tree split so the predictions are constant inside.
rich_rule <- function(edges, k) {
    j <- seq_len(k-1L)
    M <- matrix(0,k,k)
    M[cbind(j,j+1L)] <- j/sqrt(4*j^2-1)
    e <- eigen(M+t(M), symmetric = TRUE)
    h <- diff(edges)/2
    mid <- head(edges,-1L)+h
    x <- as.vector(outer(h,e$values)+mid)
    w <- as.vector(outer(h,e$vectors[1,]^2))
    stopifnot(abs(sum(w)-1)<1e-12, abs(sum(x*w))<1e-12, abs(sum(x^2*w)-1/3)<1e-12)
    list(x=x, mass=w, mid=mid)
}

rich_cuts <- function(m) {
    f <- m$forest
    stopifnot(f$num.trees == 500L, identical(f$independent.variable.names, "X"))
    unlist(Map(function(v,id) v[id[[1]]>0],f$split.values,f$child.nodeIDs))
}

rich_integrals <- function(edges, pred, k) {
    rule <- rich_rule(edges,k)
    d <- rich_design(x=rule$x)
    avg <- function(t) sum(rule$mass*t)
    l <- rep(pred$ml_l,k)
    q <- rep(pred$ml_m,k)
    r <- rep(pred$ml_r,k)
    with(d, {
        y0 <- y-p*c*tau
        y1 <- y0+c*tau
        w0 <- a
        w1 <- a+c
        ey <- avg((p-q)*(y-l))
        ew <- avg((p-q)*(w-r))
        # Verify the product formula separately by integration over Z.
        direct <- function(u,v) avg(p*(1-q)*u-(1-p)*q*v)
        stopifnot(abs(ey+avg(v*c*tau)-direct(y1-l,y0-l))<1e-10,
                  abs(ew+avg(v*c)-direct(w1-r,w0-r))<1e-10)
        clip <- pmax(0.01,pmin(0.99,q))
        ip <- function(u,v) {
            shift <- avg((p-clip)*(u/clip+v/(1-clip)))
            value <- avg(p*u/clip-(1-p)*v/(1-clip))
            stopifnot(abs(value-avg(u-v)-shift)<1e-10)
            value
        }
        c(ey=ey, ew=ew, rmse=sqrt(avg((p-q)^2)), ipy=ip(y1,y0), ipw=ip(w1,w0))
    })
}

# Average population score moments across folds before forming ratios.
rich_folds <- function(e) {
    m <- e$dml_pliv
    ids <- m$smpls[[1]]$test_ids
    stopifnot(identical(sort(as.integer(unlist(ids))), seq_len(e$n)))
    one <- function(j) {
        models <- lapply(m$models, function(a) a[[1]][[1]][[j]]$model$model)
        cuts <- lapply(models,rich_cuts)
        stopifnot(all(lengths(cuts)<=500*31))
        edges <- sort(unique(c(seq(-1,1,length.out=101),unlist(cuts))))
        test <- ids[[j]]
        dat <- data.frame(X=c(e$X[test],head(edges,-1L)+diff(edges)/2))
        pred <- lapply(models,function(a)
            predict(a,data=dat,num.threads=1)$predictions)
        for (name in names(pred))
            stopifnot(max(abs(pred[[name]][seq_along(test)]-
                        as.numeric(m$predictions[[name]])[test]))<1e-10)
        pred <- lapply(pred,tail,n=length(edges)-1L)
        fine <- rich_integrals(edges,pred,8L)
        coarse <- rich_integrals(edges,pred,4L)
        c(size=length(test), splits=length(unique(cuts$ml_m)),
          diff=max(abs(fine-coarse)),fine)
    }
    results <- parallel::mclapply(seq_along(ids),one,mc.cores=5L,mc.set.seed=FALSE)
    stopifnot(all(vapply(results,is.numeric,logical(1))))
    tab <- do.call(rbind,results)
    stopifnot(max(tab[,"diff"])<1e-9)
    avg <- function(k) weighted.mean(tab[,k],tab[,"size"])
    grid <- rich_design(40000L)
    den <- with(grid,mean(v*c))
    num <- with(grid,mean(v*c*tau))
    list(folds=tab, rich=num/den, fitted=(num+avg("ey"))/(den+avg("ew")),
         ipsw=avg("ipy")/avg("ipw"), late=with(grid,sum(c*tau)/sum(c)))
}

rich_clip <- function(e) {
    q <- as.numeric(e$dml_pliv$predictions$ml_m)
    t(vapply(c(0.005,0.01,0.02,0.05), function(b) {
        p <- pmax(b,pmin(1-b,q))
        s <- e$Z/p-(1-e$Z)/(1-p)
        c(bound=b, clipped=sum(q!=p), max_weight=max(abs(s)), stage=mean(s*e$W),
          estimate=sum(s*e$Y)/sum(s*e$W))
    }, numeric(5)))
}
