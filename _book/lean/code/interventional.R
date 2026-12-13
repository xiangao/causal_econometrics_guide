# Chapter 20, equations 15 and 16. Inspect both targeting runs at return.
med_target <- function(book="~/projects/books/causal_econometrics_guide") {
    stopifnot(as.character(packageVersion("medoutcon"))=="0.2.4")
    data.table::setDTthreads(1L)
    records <- list()
    collect <- function(e) {
        r <- with(e, {
            stopifnot(all(data$R==1),all(data$obs_weights==1),all(y_bounds==c(0,1)))
            initial <- unlist(cv_eif_results$D_star)[order(obs_valid_idx)]
            # Compare each returned pair to the prediction at the observed Z.
            z <- data$Z
            zero <- cv_eif_est$b_prime_Z_zero
            one <- cv_eif_est$b_prime_Z_one
            obs <- cv_eif_est$b_prime
            in_order <- abs(obs-(one*z+zero*(1-z)))<1e-10
            swapped <- abs(obs-(zero*z+one*(1-z)))<1e-10
            stopifnot(all(xor(in_order,swapped)))
            swapped_folds <- tapply(swapped,cv_eif_est$fold,mean)
            stopifnot(all(swapped_folds %in% 0:1))
            stopifnot(max(abs(initial-tmle_out$theta-tmle_out$eif))<1e-12)
            # Recompute at common final values. u is held fixed by the package.
            b <- ipw_prime*c_star_Z_natural*(data$Y-b_prime_Z_natural)
            q <- ipw_prime*cv_eif_est$u_int_diff*(data$Z-q_prime_Z_one)
            v <- ipw_star*(v_pseudo-v_star_tmle)
            scores <- c(Y=mean(b),Z=mean(q),M=mean(v))
            list(initial=initial,final=(b+q+v+v_star_tmle-tml_est)[order(obs_valid_idx)],
                 summary=c(a=contrast[1],source=contrast[2],iterations=n_iter,
                    reversed=sum(swapped_folds),tolerance=tilt_stop_crit,scores,initial=mean(initial),
                    targeted=tml_est,reported=mean(tmle_out$eif)))
        })
        records[[length(records)+1L]] <<- r
    }
    pkg <- asNamespace("medoutcon")
    trace("est_tml",where=pkg,exit=bquote(.(collect)(environment())),print=FALSE)
    on.exit(untrace("est_tml",where=pkg),add=TRUE)
    lines <- readLines(file.path(book,"mediation.qmd"))
    env <- new.env(parent=globalenv())
    cache <- new.env(parent=globalenv())
    for (i in 7:10) {
        start <- grep(sprintf("^```\\{r med%d,",i),lines)
        stopifnot(length(start)==1L)
        end <- min(which(lines=="```" & seq_along(lines)>start))
        if (i==10) state <- .Random.seed
        invisible(capture.output(eval(parse(text=lines[(start+1):(end-1)]),env)))
        db <- Sys.glob(file.path(book,"mediation_cache","html",sprintf("med%d_*.rdx",i)))
        stopifnot(length(db)==1)
        lazyLoad(sub("\\.rdx$","",db),cache)
    }
    stopifnot(length(records)==2,identical(as.matrix(env$example_data),as.matrix(cache$example_data)))
    fit <- function(x) c(theta=x$theta,se=sqrt(x$var),reported=mean(x$eif))
    estimates <- rbind(one_step=fit(env$os_de),tmle=fit(env$tmle_de))
    for (key in c("os_de","tmle_de"))
        stopifnot(max(abs(fit(env[[key]])-fit(cache[[key]])))<1e-8,
                  max(abs(env[[key]]$eif-cache[[key]]$eif))<1e-7)
    details <- do.call(rbind,lapply(records,`[[`,"summary"))
    initial <- records[[2]]$initial-records[[1]]$initial
    final <- records[[2]]$final-records[[1]]$final
    stopifnot(all(details[,"a"]==0:1),all(details[,"source"]==0),
              max(abs(initial-env$tmle_de$theta-env$tmle_de$eif))<1e-12,
              abs(sd(initial)/sqrt(length(initial))-sqrt(env$tmle_de$var))<1e-12)
    original <- env$tmle_de
    # Sensitivity check. Move the first two records with Z=1 to the front.
    lead <- head(which(env$example_data$Z==1),2L)
    env$example_data <- env$example_data[c(lead,setdiff(seq_len(nrow(env$example_data)),lead))]
    assign(".Random.seed",state,envir=globalenv())
    invisible(capture.output(eval(parse(text=lines[(start+1):(end-1)]),env)))
    moved <- do.call(rbind,lapply(records[3:4],`[[`,"summary"))
    reordered <- fit(env$tmle_de)
    # At expression 8, the weighted pseudo-outcome has already been summed.
    # Only the two Z-specific labels used for targeting remain to be assigned.
    piece <- body(get("fit_nuisance_v",pkg))[[8]]
    stopifnot(any(grepl("b_pred_A_prime_Z_zero",deparse(piece),fixed=TRUE)))
    trace("fit_nuisance_v",where=pkg,at=8L,print=FALSE,tracer=quote({
        if (identical(as.numeric(unique(train_data$Z)),c(1,0))) v_pseudo <- rev(v_pseudo)
    }))
    on.exit(untrace("fit_nuisance_v",where=pkg),add=TRUE)
    assign(".Random.seed",state,envir=globalenv())
    invisible(capture.output(eval(parse(text=lines[(start+1):(end-1)]),env)))
    fixed <- do.call(rbind,lapply(records[5:6],`[[`,"summary"))
    stopifnot(all(fixed[,"reversed"]==0),
              max(abs(records[[3]]$initial-records[[5]]$initial))<1e-10,
              max(abs(records[[4]]$initial-records[[6]]$initial))<1e-10)
    list(estimates=estimates,details=details,lead=lead,moved=moved,fixed=fixed,
         sensitivity=rbind(reordered=reordered,relabeled=fit(env$tmle_de)),
         comparison=c(initial=mean(initial),targeted=original$theta,
              reported=mean(original$eif),recomputed=mean(final),
              initial_se=sd(initial)/sqrt(length(initial)),updated_se=sd(final)/sqrt(length(final))))
}

# Enumerate (W,A,Z,M,Y) and evaluate the direct-effect gradient.
med_law <- function() {
    d <- expand.grid(w1=0:1,w2=0:1,w3=0:1,a=0:1,z=0:1,m=0:1,y=0:1)
    d$id <- with(d,1+w1+2*w2+4*w3)
    d$p <- with(d,{
        k <- w1+w2+w3
        prob <- function(x,p) dbinom(x,1,p)
        prob(w1,.6)*prob(w2,.3)*prob(w3,.2+(w1+w2)/3) *
            prob(a,plogis(k-2))*prob(z,plogis(-log(2)+k/3-a+.2)) *
            prob(m,plogis(log(3)*(w1+w2)+2*a-2*z))*prob(y,plogis(1/(k-z+a+m)))
    })
    stopifnot(abs(sum(d$p)-1)<1e-12)
    # A marginal is returned at each of the original 128 rows.
    marg <- function(p,...) ave(p,...,FUN=sum)
    functional <- function(p,a,c,full=FALSE) {
        w <- marg(p,d$id)
        ga <- marg(p*(d$a==a),d$id)/w
        gc <- marg(p*(d$a==c),d$id)/w
        q <- marg(p*(d$a==a),d$id,d$z)/(w*ga)
        t <- marg(p*(d$a==c),d$id,d$m)/(w*gc)
        den <- marg(p*(d$a==a),d$id,d$z,d$m)
        j <- den/(w*ga)
        b <- marg(p*(d$a==a)*d$y,d$id,d$z,d$m)/den
        u <- marg(t*b,d$id,d$z)/4
        v <- marg(q*b,d$id,d$m)/4
        base <- marg(q*t*b,d$id)/4
        theta <- sum(p*base)
        if (!full) return(theta)
        weight <- (d$a==a)/ga*q*t/j
        iy <- weight*(d$y-b)
        iz <- (d$a==a)/ga*(u-base)
        im <- (d$a==c)/gc*(v-base)
        inf <- cbind(W=base-theta,Y=iy,Z=iz,M=im)
        stopifnot(max(abs(colSums(p*inf)))<1e-12,abs(sum(p*weight)-1)<1e-12)
        # Verify reverse-probability representation.
        h <- function(k) marg(p*(d$a==k),d$id,d$m)/marg(p,d$id,d$m)
        r <- den/marg(p*(d$a==a),d$id,d$m)
        stopifnot(max(abs(q*t/j-ga/gc*q/r*h(c)/h(a)))<1e-11)
        list(mean=theta,ordinary=sum(p*(d$a==a)*d$y/ga),inf=inf,weight=weight)
    }
    p <- d$p
    a <- functional(p,1,0,TRUE)
    b <- functional(p,0,0,TRUE)
    h <- functional(p,1,1,TRUE)
    theta <- a$mean-b$mean
    phi <- a$inf-b$inf
    check <- function(i) {
        direction <- as.numeric(seq_along(p)==i)-p
        value <- function(t) functional(p+t*direction,1,0)-functional(p+t*direction,0,0)
        step <- 1e-8
        (value(step)-value(-step))/(2*step)
    }
    index <- which(p>0)
    error <- max(abs(vapply(index,check,0.0)-rowSums(phi)[index]))
    cov <- crossprod(phi,p*phi)
    stopifnot(error<1e-5,max(abs(cov[1,2:4]),abs(cov[2,3:4]))<1e-11)
    truth <- c(IDE=theta,IIE=h$mean-a$mean,total=h$mean-b$mean,ATE=h$ordinary-b$ordinary)
    list(truth=truth,moments=cov,se=sqrt(sum(cov)/1000),error=error,
         cells=length(index),population=med_projection(d,a,b))
}

# Population score roots for the main-effect logistic working models.
# g and q are correct, so the population Z correction is zero and the
# mediator correction plus baseline term equals the standardized fit.
med_projection <- function(d,treated,control) {
    fit <- function(form) {
        g <- glm(form,data=d,weights=p*1e6,family=quasibinomial(),
                 control=glm.control(epsilon=1e-13,maxit=100))
        err <- max(abs(crossprod(model.matrix(g),d$p*(g$y-fitted(g)))))
        stopifnot(g$converged,err<1e-8)
        fitted(g)
    }
    h <- fit(a~w1+w2+w3+m)
    r <- fit(z~w1+w2+w3+a+m)
    f <- fit(y~w1+w2+w3+a+z+m)
    stopifnot(min(h)>.005,max(h)<.995)
    g <- with(d,plogis(w1+w2+w3-2))
    q <- with(d,plogis(-log(2)+(w1+w2+w3)/3-a+.2))
    ratio <- ifelse(d$z==1,q/r,(1-q)/(1-r))
    project <- function(a,truth) {
        weight <- (d$a==a)/(1-g)*ratio*(1-h)/if(a==1) h else (1-h)
        mass <- sum(d$p*weight)
        plugin <- sum(d$p*truth$weight*f)
        resid <- sum(d$p*weight*(d$y-f))
        bias <- sum(d$p*(weight/mass-truth$weight)*(d$y-f))
        stopifnot(abs(plugin+resid/mass-truth$mean-bias)<1e-11)
        c(mass=mass,truth=truth$mean,plugin=plugin,raw=plugin+resid,
          normalized=plugin+resid/mass,bias=bias)
    }
    t <- project(1,treated)
    c0 <- project(0,control)
    rbind(treated=t,control=c0,IDE=c(NA,(t-c0)[-1]))
}
