We check the endpoint formula against the chapter’s fitted regressions
and examine the conditional distribution of one refit. The eight rows
give the joint distribution of profile X, treatment A and outcome Y.
Counts divided by 400 give their probabilities. We use a sensitivity
level of 1.5 and allow a separate propensity and quantile for each
profile.

In the earlier two-profile example the last two counts were 20 and 30.
In that control cell the probability of the smaller value of −Y is 0.6.
The target quantile level is also 0.6, so every cutoff between the two
values minimizes loss. We change those counts to 25 and 25. The profile
and treatment probabilities stay fixed.

    x <- rep(0:1, each=4)
    a <- rep(c(1,1,0,0), 2)
    y <- c(0,2,-1,1,4,6,2,4)
    counts <- c(35,15,75,75,30,120,25,25)
    p <- counts/sum(counts)
    L <- 1.5
    tau <- L/(1+L)
    margin <- function(weights) {
      z <- expand.grid(profile=0:1, arm=0:1, sign=c(1,-1))
      z$gap <- apply(z,1,function(r) {
        i <- x==r[1] & a==r[2]
        v <- r[3]*y[i]
        w <- weights[i]/sum(weights[i])
        q <- min(v[vapply(v,function(t) sum(w[v<=t]) >= tau, logical(1))])
        min(tau-sum(w[v<q]),sum(w[v<=q])-tau)
      })
      z
    }
    before <- margin(c(counts[1:6],20,30))
    after <- margin(counts)
    print(data.frame(before, regular=after$gap))

    ##   profile arm sign gap regular
    ## 1       0   0    1 0.1     0.1
    ## 2       1   0    1 0.2     0.1
    ## 3       0   1    1 0.1     0.1
    ## 4       1   1    1 0.4     0.4
    ## 5       0   0   -1 0.1     0.1
    ## 6       1   0   -1 0.0     0.1
    ## 7       0   1   -1 0.3     0.3
    ## 8       1   1   -1 0.2     0.2

    stopifnot(min(before$gap)==0, min(after$gap)>.0999)

For a given arm, the estimated propensity is the share of the profile in
that arm. The quantile weights are constant within an arm and profile.
We evaluate loss at both possible cutoffs and take the smaller value.
Each column of the count matrix represents one study or one resample.

    bounds <- function(w) {
      w <- matrix(w, nrow=8)
      arm <- function(d, sign) {
        num <- den <- 0
        for (u in 0:1) {
          j <- x==u & a==d
          v <- sign*y[j]
          m <- w[j,,drop=FALSE]
          size <- colSums(m)
          e <- size/colSums(w[x==u,,drop=FALSE])
          stopifnot(all(e>0 & e<1))
          loss <- function(q) colSums(m*(pmax(q-v,0) + tau*(v-q)))
          best <- pmin(loss(v[1]),loss(v[2]))
          num <- num + colSums(m*v)/e + (L-1/L)*(1-e)/e*best
          den <- den + size/e
        }
        num/den
      }
      rbind(lower=-arm(1,-1)-arm(0,1),upper=arm(1,1)+arm(0,-1))
    }
    direct <- function(w) {
      i <- rep(seq_along(w),w)
      X <- cbind(1,x[i])
      fit <- glm.fit(X,a[i],family=binomial())
      stopifnot(fit$converged)
      arm <- function(d,sign) {
        j <- a[i]==d
        v <- sign*y[i[j]]
        G <- X[j,,drop=FALSE]
        e <- if(d==1) fit$fitted.values[j] else 1-fit$fitted.values[j]
        b <- suppressWarnings(quantreg::rq.wfit(G,v,tau=tau,weights=(1-e)/e,
                                               method="br"))$coefficients
        q <- drop(G %*% b)
        r <- v-q
        (sum(r*(1+L^sign(r)*(1-e)/e))+sum(q/e))/sum(1/e)
      }
      c(lower=-arm(1,-1)-arm(0,1),upper=arm(1,1)+arm(0,-1))
    }
    set.seed(51201)
    W <- cbind(counts,rmultinom(1000,400,p))
    fits <- do.call(cbind,parallel::mclapply(seq_len(ncol(W)),function(i) direct(W[,i]),
                                            mc.cores=6))
    error <- max(abs(fits-bounds(W)))
    print(c(bounds(p)[,1],max_error=error))

    ##        lower        upper    max_error
    ## 1.333333e+00 1.895833e+00 6.453282e-12

    stopifnot(identical(dim(fits),c(2L,1001L)),
              is.finite(error),error<1e-7)

We compute each endpoint’s derivative with respect to the eight
frequencies. The variance is the variance of the derivative evaluated at
a randomly selected row. We check the derivatives by perturbing the
table toward each row and using centered differences.

    D <- numDeriv::jacobian(function(z) as.numeric(bounds(z)),p)
    influence <- sweep(D,1,drop(D%*%p))
    fd <- vapply(seq_along(p),function(i) {
      step <- 1e-6*(diag(8)[,i]-p)
      drop((bounds(p+step)-bounds(p-step))/(2e-6))
    },numeric(2))
    sd_limit <- sqrt(drop(influence^2 %*% p))
    stopifnot(max(abs(fd-influence))<1e-6,all(sd_limit>0))
    print(data.frame(endpoint=c("lower","upper"),sd_limit))

    ##   endpoint sd_limit
    ## 1    lower 2.026811
    ## 2    upper 2.489772

For each sample size we hold the eight proportions at their stated
values. We generate 100,000 independent multinomial resamples of that
size, recomputing both endpoints. We subtract the original endpoint,
multiply by the square root of the sample size and divide by the
limiting standard deviation. We report the largest absolute distance
between the empirical distribution function and the standard normal
distribution function. The 100,000 repetitions estimate the law of a
single refit.

    check <- function(n) {
      set.seed(51900+n)
      z <- sqrt(n)*sweep(bounds(rmultinom(100000,n,p)),1,bounds(p)[,1])/sd_limit
      distance <- function(v) {
        u <- pnorm(sort(v))
        i <- seq_along(v)
        max(i/length(v)-u, u-(i-1)/length(v))
      }
      data.frame(n,endpoint=rownames(z),mean=rowMeans(z),sd=apply(z,1,sd),
                 distance=apply(z,1,distance),row.names=NULL)
    }
    out <- do.call(rbind,parallel::mclapply(c(400,4000,40000),check,mc.cores=3))
    print(out,digits=5,row.names=FALSE)

    ##      n endpoint       mean      sd  distance
    ##    400    lower  0.0130169 1.02195 0.0075299
    ##    400    upper -0.0263944 1.00274 0.0081602
    ##   4000    lower  0.0024683 1.00188 0.0032084
    ##   4000    upper  0.0020242 1.00072 0.0020949
    ##  40000    lower -0.0014771 0.99735 0.0027889
    ##  40000    upper -0.0016281 0.99703 0.0033542

The calculation conditions on specific tables. The Lean proof allows
random empirical proportions and keeps the number of refits in the
reported interval fixed at 1,000.
