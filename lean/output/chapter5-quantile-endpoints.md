Say I have 200 people with one profile and 200 with another. I treat a
quarter of the first 200 and three quarters of the other 200. I get just
two outcomes in each arm for a given profile. How do I handle ties? What
if I leave the profile out? We’ll try an odds ratio of 1.5. We can run
the regressions in the book on 400 equally weighted rows to get the
exact population answers.

    cells <- data.frame(x=rep(0:1, each=4), a=rep(c(1,1,0,0),2),
                        y=c(0,2,-1,1,4,6,2,4),
                        count=c(35,15,75,75,30,120,20,30))
    d <- cells[rep(seq_len(nrow(cells)), cells$count), ]
    ps <- glm(a ~ x, d, family=binomial())
    p <- fitted(ps)
    stopifnot(max(abs(p - (.25 + .5*d$x))) < 1e-9)
    L <- 1.5
    tau <- L / (1+L)

Suppose I’ve lined everybody up by outcome within a profile and reached
the quantile for the first time. I give everybody below it the low
weight and everybody above it the high weight. What’s left? I can put
just enough weight on the people at the quantile to get the nominal
inverse probability on average. I divide the weighted total for the arm
by 400.

    calibrate <- function(v,e,weights=FALSE) {
      q <- unname(quantile(v, tau, type=1))
      lo <- 1 + (1-e)/(e*L)
      hi <- 1 + L*(1-e)/e
      tie <- (length(v)/e - lo*sum(v<q) - hi*sum(v>q)) / sum(v==q)
      wt <- ifelse(v<q,lo,ifelse(v>q,hi,tie))
      stopifnot(tie >= lo-1e-12, tie <= hi+1e-12, abs(mean(wt)-1/e)<1e-12)
      if(weights) return(wt)
      c(q=q, low=lo, tie=tie, high=hi, value=sum(v*wt)/nrow(d))
    }
    single <- function(v,e,G,L) {
      tau <- L/(1+L)
      r <- (1-e)/e
      b <- suppressWarnings(quantreg::rq.wfit(G,v,tau=tau,weights=r,method="br"))$coefficients
      q <- drop(G %*% b)
      raw <- (sum((v-q)*(1+L^sign(v-q)*r)) + sum(q/e))/sum(1/e)
      risk <- sum(r*(pmax(0,q-v)+tau*(v-q)))
      via_loss <- (sum(v/e) + (L-1/L)*risk)/sum(1/e)
      stopifnot(abs(raw-via_loss)<1e-10)
      raw
    }
    arm <- function(a,sign) {
      i <- d$a==a
      v <- sign*d$y[i]
      x <- d$x[i]
      e <- if(a==1) p[i] else 1-p[i]
      tab <- t(sapply(0:1, function(u) calibrate(v[x==u],mean(e[x==u]))))
      print(data.frame(arm=a,sign=sign,profile=0:1,tab),digits=6)
      c(calibrated=sum(tab[,"value"]), full=single(v,e,cbind(1,x),L),
        intercept=single(v,e,matrix(1,length(x),1),L))
    }
    bounds <- rbind(lower=-arm(1,-1)-arm(0,1), upper=arm(1,1)+arm(0,-1))

    ##   arm sign profile  q     low     tie high  value
    ## 1   1   -1       0  0 3.00000 4.42857  5.5 -0.225
    ## 2   1   -1       1 -6 1.22222 1.29167  1.5 -2.775
    ##   arm sign profile q     low     tie high     value
    ## 1   0    1       0 1 1.22222 1.44444  1.5 0.0416667
    ## 2   0    1       1 4 3.00000 4.66667  5.5 1.7000000
    ##   arm sign profile q     low     tie high   value
    ## 1   1    1       0 0 3.00000 3.35714  5.5 0.41250
    ## 2   1    1       1 6 1.22222 1.36111  1.5 2.81667
    ##   arm sign profile  q     low     tie high      value
    ## 1   0   -1       0  1 1.22222 1.44444  1.5  0.0416667
    ## 2   0   -1       1 -4 3.00000 3.00000  5.5 -1.4500000

    print(bounds,digits=7)

    ##       calibrated     full intercept
    ## lower   1.258333 1.258333     0.925
    ## upper   1.820833 1.820833     2.175

    stopifnot(max(abs(bounds[,1]-bounds[,2]))<1e-9,
              bounds[1,3]<bounds[1,1], bounds[2,3]>bounds[2,1])

Now take the profile dummy out of just the quantile regressions. I had
the calibrated endpoints with it in. I get a wider interval at both ends
with it out even with the very same propensity fit. How much is sampling
error? None since I’ve used the whole population.

## Can both arm weights hold together?

To see if I can get these answers I put the observed probabilities for
the treated outcomes down the side and for the controls across the top.
The reweighted margins tell me what to put in for the other arm. I split
the treated probability in two, using the largest and smallest control
to treatment odds I’m allowed. For each part I multiply the two marginal
distributions and scale back to the size of the part. Multiply the
treated probabilities by the corresponding odds for the controls. Then I
add the two parts back together.

    couple <- function(x,s) {
      sub <- d[d$x==x,]
      e <- mean(sub$a)
      margin <- function(k,sgn) {
        v <- sub$y[sub$a==k]
        ep <- if(k==1) e else 1-e
        wt <- calibrate(sgn*v,ep,weights=TRUE)
        data.frame(y=sort(unique(v)),
                   observed=as.numeric(table(v))/nrow(sub),
                   potential=as.numeric(tapply(wt,v,sum))/nrow(sub))
      }
      m1 <- margin(1,s)
      m0 <- margin(0,-s)
      A <- m1$observed
      B <- m1$potential-A
      D <- m0$observed
      C <- m0$potential-D
      lo <- (1-e)/(e*L)
      hi <- L*(1-e)/e
      product <- function(row,col) {
        stopifnot(abs(sum(row)-sum(col))<1e-12,min(row,col)> -1e-12)
        if(sum(row)<1e-12) return(matrix(0,length(row),length(col)))
        outer(row,col)/sum(row)
      }
      rowHi <- (B-lo*A)/(hi-lo)
      colHi <- (D-lo*C)/(hi-lo)
      H <- product(rowHi,colHi)
      M <- product(A-rowHi,C-colHi)
      T <- M+H
      U <- lo*M+hi*H
      total <- T+U
      keep <- total>1e-12
      ratio <- T[keep]/U[keep] * (1-e)/e
      error <- max(abs(c(sum(total)-1,rowSums(T)-A,colSums(U)-D,
                         rowSums(total)-m1$potential,colSums(total)-m0$potential)))
      stopifnot(error<1e-12,min(T,U)> -1e-12,
                min(ratio)>=1/L-1e-12,max(ratio)<=L+1e-12)
      c(contrast=sum(outer(m1$y,m0$y,"-")*total),error=error,
        min_ratio=min(ratio),max_ratio=max(ratio))
    }
    joint <- rbind(lower0=couple(0,-1),lower1=couple(1,-1),
                   upper0=couple(0,1),upper1=couple(1,1))
    print(joint,digits=6)

    ##        contrast       error min_ratio max_ratio
    ## lower0 0.366667 2.22045e-16  0.666667   1.50000
    ## lower1 2.150000 8.32667e-17  0.666667   1.33333
    ## upper0 0.908333 1.11022e-16  0.666667   1.45098
    ## upper1 2.733333 3.33067e-16  0.666667   1.50000

    attained <- c(mean(joint[1:2,1]),mean(joint[3:4,1]))
    stopifnot(max(abs(attained-bounds[,"calibrated"]))<1e-9)

Why do I need two tables? I need one joint distribution of treatment and
both potential outcomes per profile at a given endpoint. I can use a
different one at the other. The last two entries are the smallest and
largest conditional treatment odds relative to nominal.

## NHEFS

On NHEFS I tried both signs in both arms at all eleven levels in the
book. Each time I used the function above to check the residual
calculation against the weighted loss.

    nhefs <- causaldata::nhefs_complete
    fit <- glm(qsmk ~ sex + age + race + education + smokeintensity +
                 smokeyrs + exercise + active + wt71,
               data=nhefs, family=binomial())
    G <- model.matrix(fit)
    y <- nhefs$wt82_71
    a <- nhefs$qsmk
    e <- predict(fit,type="response")
    run <- function(L) {
      bound <- function(k,s) {
        i <- a==k
        single(s*y[i],if(k==1) e[i] else 1-e[i],G[i,,drop=FALSE],L)
      }
      c(lower=-bound(1,-1)-bound(0,1), upper=bound(1,1)+bound(0,-1))
    }
    grid <- seq(1,2,.1)
    values <- t(vapply(grid,run,numeric(2)))
    print(data.frame(L=grid,values),digits=6)

    ##      L      lower   upper
    ## 1  1.0  3.3386977 3.33870
    ## 2  1.1  2.7866700 3.89518
    ## 3  1.2  2.2881431 4.40606
    ## 4  1.3  1.8351348 4.87891
    ## 5  1.4  1.4191850 5.31734
    ## 6  1.5  1.0353692 5.72517
    ## 7  1.6  0.6807051 6.10797
    ## 8  1.7  0.3508438 6.46823
    ## 9  1.8  0.0427933 6.80973
    ## 10 1.9 -0.2456229 7.13488
    ## 11 2.0 -0.5182749 7.44260

    stopifnot(all(diff(values[,1])<=1e-9),all(diff(values[,2])>=-1e-9))

If the two answers agree does that tell us either regression is right on
NHEFS? Does it tell us how often we cover with the bootstrap
percentiles? I’ve only checked the formulas on the data we have.

## Quantile regression accuracy

We can bound the optimization error without knowing the population
quantile. Give each row in the arm a dual score in the allowed interval.
For residuals away from zero, we take the slope of the weighted loss
with respect to the prediction. At the fitted cutoff we solve the column
equations and clip any roundoff at the interval endpoints. We set the
scores outside the arm to zero. We divide the objective discrepancy and
column residuals by the full sample size. This is the convention in
`DualCheck.compare`.

    check_dual <- function(k,s,L) {
      i <- a==k
      X <- G[i,,drop=FALSE]
      v <- s*y[i]
      ep <- if(k==1) e[i] else 1-e[i]
      w <- (1-ep)/ep
      tau <- L/(1+L)
      b <- suppressWarnings(quantreg::rq.wfit(X,v,tau=tau,weights=w,method="br"))$coefficients
      residual <- drop(v-X%*%b)
      active <- abs(residual)<1e-8
      stopifnot(sum(active)==ncol(X),qr(X[active,,drop=FALSE])$rank==ncol(X))
      dual <- w*((residual<0)-tau)
      dual[active] <- solve(t(X[active,,drop=FALSE]),
                            -crossprod(X[!active,,drop=FALSE],dual[!active]))
      dual <- pmin(pmax(dual,-tau*w),(1-tau)*w)
      loss <- sum(w*(pmax(0,-residual)+tau*residual))
      c(gap=abs(loss+sum(v*dual))/length(a),
        column=max(abs(crossprod(X,dual)))/length(a))
    }
    cases <- expand.grid(k=0:1,s=c(-1,1),L=grid)
    checks <- vapply(seq_len(nrow(cases)),function(i)
      check_dual(cases$k[i],cases$s[i],cases$L[i]),numeric(2))
    print(apply(checks,1,max))

    ##          gap       column
    ## 5.807757e-16 1.923819e-15

    print(max(abs(crossprod(G,e-a)))/length(a))

    ## [1] 1.44379e-12

    stopifnot(ncol(checks)==44,max(checks)<1e-8)

Here I could get a square matrix of full rank just picking rows at the
fitted cutoff. Any dual scores satisfying the inequalities will do for
the proof.