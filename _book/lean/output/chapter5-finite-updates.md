What if we can’t even fit the regression in the usual way? We tried the
updates on two fixed samples starting at zero with a tolerance of 1/n.
We used floating point here. In Lean we work with real numbers.

Give half the people a regressor of −1 and leave them untreated. Give
the other half a 1 and treat them all. We can separate them with the
slope alone. We can’t get the logit score to zero with finite
coefficients.

    logistic_steps <- function(n) {
      z <- cbind(1,c(-1,1))
      a <- c(0,1)
      q <- c(.5,.5)
      eps <- 1/n
      C <- sum(q*z^2)
      step <- eps/(eps+2*C)
      decrease <- step*eps/2
      cost <- function(b) {
        eta <- drop(z %*% b)
        sum(q*(log1p(exp(eta))-a*eta))
      }
      b <- c(0,0)
      budget <- floor(cost(b)/decrease)+1
      k <- 0
      repeat {
        score <- drop(crossprod(z,q*(plogis(drop(z %*% b))-a)))
        bad <- which(abs(score) > eps)
        if (!length(bad)) break
        j <- bad[1]
        old <- cost(b)
        b[j] <- b[j] - step*sign(score[j])
        k <- k+1
        stopifnot(k <= budget,cost(b) <= old-decrease+1e-12)
      }
      stopifnot(max(abs(score)) <= eps)
      c(n=n,steps=k,budget=budget,slope=b[2],max_score=max(abs(score)))
    }

Now take four observations with outcomes 0, 1, 1 and 3 and give each
weight one quarter. Put in the same constant twice. We know the 0.6
quantile is one but how much of it goes on each coefficient? We have
more than one solution. We used odds of one and put everybody in the
arm. We get 0.4 for the minimum.

We could be here for millions of steps with this choice of step size so
we compiled the inner loop and ran different sample sizes in parallel.
We can also save some work. Either column gives us the sum of the dual
coordinates. Multiply this sum by −4 and by the penalty weight to get
the prediction for everybody. We did the final checks with the full
design matrix too.

    Rcpp::cppFunction('
    NumericVector tied_updates(NumericVector y, NumericVector w, double tau,
                               double eps, double M, double H, double step,
                               double decrease, double budget) {
      double d[4] = {0,0,0,0};
      double last = H;
      for (double k = 0; k <= budget; k++) {
        double total = d[0]+d[1]+d[2]+d[3];
        double q = -4*M*total;
        double linear = 0, objective = 0;
        for (int i = 0; i < 4; i++) {
          linear += d[i]*y[i];
          objective += w[i]*(std::max(0.0,q-y[i])+tau*(y[i]-q));
        }
        double cost = H+linear+2*M*total*total;
        if (k > 0 && cost > last-decrease+1e-12) stop("Insufficient decrease");
        if (objective+linear <= eps) {
          return NumericVector::create(k,d[0],d[1],d[2],d[3]);
        }
        last = cost;
        for (int i = 0; i < 4; i++) {
          double v = w[i]*((y[i] < q)-tau);
          d[i] += step*(v-d[i]);
        }
      }
      stop("Iteration bound exceeded");
    }')
    dual_steps <- function(n) {
      y <- c(0,1,1,3)
      X <- matrix(1,length(y),2)
      w <- rep(.25,4)
      tau <- .6
      eps <- 1/n
      H <- sum(w*abs(y))
      M <- (H+1)/eps^2
      C <- M*sum(colSums(abs(X)*w)^2)
      step <- eps/(eps+2*C)
      decrease <- step*eps/2
      budget <- floor(H/decrease)+1
      ans <- tied_updates(y,w,tau,eps,M,H,step,decrease,budget)
      k <- ans[1]
      d <- ans[-1]
      balance <- drop(crossprod(X,d))
      b <- -2*M*balance
      q <- drop(X %*% b)
      objective <- sum(w*(pmax(0,q-y)+tau*(y-q)))
      gap <- objective+sum(d*y)
      stopifnot(all(-tau*w <= d), all(d <= (1-tau)*w),
                max(abs(balance)) <= eps, gap <= eps,
                objective >= .4-1e-12, objective <= .4+2*eps)
      c(n=n,steps=k,budget=budget,quantile=q[1],objective=objective,
        column=max(abs(balance)),gap=gap)
    }
    sizes <- c(20,40,80)
    runs <- parallel::mclapply(sizes, function(n)
      list(logistic=logistic_steps(n), dual=dual_steps(n)), mc.cores=3)
    stopifnot(all(vapply(runs,is.list,logical(1))))
    print(do.call(rbind,lapply(runs,`[[`,"logistic")),digits=10)

    ##       n steps budget       slope     max_score
    ## [1,] 20   239   2246 2.950617284 0.04970734510
    ## [2,] 40   590   8928 3.664596273 0.02497479335
    ## [3,] 80  1403  35601 4.370716511 0.01248434968

    print(do.call(rbind,lapply(runs,`[[`,"dual")),digits=10)

    ##       n    steps    budget    quantile    objective          column
    ## [1,] 20   149387   3600050 1.000220434 0.4000330651 2.778390095e-04
    ## [2,] 40  1595841  57600100 1.000119034 0.4000178550 6.945271067e-05
    ## [3,] 80 15964135 921600200 1.000005895 0.4000008843 1.736121345e-05
    ##                gap
    ## [1,] 0.04998802572
    ## [2,] 0.02499932715
    ## [3,] 0.01249975100

How many steps should we allow? We divided the starting cost by the
decrease we could count on, rounded down and added one. We stopped as
soon as the checks passed. Comparing with (1, 0) we can bound the excess
quantile loss by twice the tolerance. Here we checked that we stop and
get close enough. We need more assumptions on the population for the
bootstrap coverage result.