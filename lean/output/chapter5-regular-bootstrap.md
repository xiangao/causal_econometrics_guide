Let’s change just two numbers in our earlier example and check the
endpoint formula against the regressions in the book. What distribution
should we get if we refit once given the data? I use 1.5 for sensitivity
and a separate propensity and quantile for each profile. Divide the
eight counts by 400 for the distribution of profile X, treatment A and
outcome Y.

I had 20 and 30 in the last two rows. So in that control cell I got the
smaller value of −Y with probability 0.6. Since I want the 0.6 quantile
I could put the cutoff anywhere between the two values and do just as
well. Try 25 and 25. I haven’t changed how often I get either profile or
treatment.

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

Each column of counts gives us a study or a resample. In a given profile
take the fraction in the arm for the fitted propensity. Everybody with
that profile in the same arm gets the same quantile weight. Just try
both cutoffs and take the smaller loss.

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

How much does each endpoint change if I move a little probability toward
one of the eight rows? I differentiated with respect to all eight
frequencies and checked my answers by going a little both ways. Pick a
row at random and look up its derivative. We want the variance of this
number.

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

Suppose I increase the sample size keeping all eight proportions the
same. For each size I drew 100,000 independent multinomial resamples of
that size. I calculated both endpoints again, subtracted the original,
multiplied by the square root of sample size and divided by the limiting
standard deviation. I took the biggest absolute difference between the
empirical and standard normal distribution functions. Why 100,000? I
want a good estimate of the distribution of just one refit.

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

Here I conditioned on the table I picked. In the Lean proof we allow the
table proportions to vary. Also we only use 1,000 refits for the
interval there and we keep that number fixed.