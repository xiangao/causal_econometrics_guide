We check the update formulas on two fixed samples that violate familiar
regression regularity conditions. We use a tolerance of 1/n and start at
zero. The calculations use floating-point arithmetic. The Lean proof
concerns real arithmetic.

In the first sample, half the observations have regressor −1 and
treatment zero. The others have regressor 1 and treatment one. The slope
separates the groups. No finite coefficient vector solves the logistic
score equation.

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

In the second sample, the outcomes 0, 1, 1 and 3 each carry a quarter of
the mass. Both regression columns are constant and equal. The fitted
quantile at level 0.6 is one. The coefficients are nonunique. Here we
use unit odds and take all rows to be in the arm. The objective at the
optimum is 0.4.

The conservative step can require millions of updates. We compile the
inner loop and run the sample sizes in parallel. Both column sums equal
the sum of the dual coordinates. The common prediction is therefore −4
times that sum times the penalty weight. We also compute the final
checks from the full design matrix.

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

The reported budget divides the initial cost by the guaranteed decrease,
rounds down and adds one. The updates stop as soon as the checks pass.
We use the vector (1, 0) to bound the excess quantile objective by twice
the tolerance. These examples test termination and accuracy. The
bootstrap coverage theorem requires further population assumptions.
