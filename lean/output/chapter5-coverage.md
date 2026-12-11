We test coverage of the entire population sensitivity interval at a
prespecified odds bound of 1.5. Treatment is Bernoulli with probability
0.3. Independently across people, the binary outcome has success
probability 0.25 under control and either 0.30 or 0.40 under treatment.
We use no baseline covariates. At 0.40, the treated outcome distribution
has every value from zero to one as a minimizing upper-bound quantile.
At 0.30, the upper-bound quantile is unique.

For a binary outcome with success probability p and arm probability e,
evaluating the upper-bound objective at both candidate quantiles gives
the formula below. Applying it to the complement gives the lower bound.
In each sample and resample we estimate the arm probabilities and both
success probabilities from the four cell counts.

    upper <- function(p,e,L) p + (1-e)*pmin((L-1)*p, (1-1/L)*(1-p))
    bounds <- function(count,L) {
      control <- count[1,]+count[2,]
      treated <- count[3,]+count[4,]
      stopifnot(all(control>0 & treated>0))
      e <- treated/(treated+control)
      p0 <- count[2,]/control
      p1 <- count[4,]/treated
      rbind(lower=1-upper(1-p1,e,L)-upper(p0,1-e,L),
            upper=upper(p1,e,L)+upper(1-p0,1-e,L)-1)
    }
    # Compare against the chapter's residual-weight calculation on binary samples.
    for (successes in c(30,40,55)) {
      y <- as.numeric(seq_len(100) <= successes)
      e <- .3
      L <- 1.5
      q <- quantreg::rq.wfit(matrix(1,100,1), y, tau=L/(1+L),
                             weights=rep((1-e)/e,100))$coefficients[1]
      residual <- y-q
      direct <- mean(residual*(1+L^sign(residual)*(1-e)/e)+q/e)*e
      stopifnot(abs(direct-upper(mean(y),e,L)) < 1e-10)
    }

    ## Warning in rq.fit.br(wx, wy, tau = tau, ...): Solution may be nonunique
    ## Warning in rq.fit.br(wx, wy, tau = tau, ...): Solution may be nonunique
    ## Warning in rq.fit.br(wx, wy, tau = tau, ...): Solution may be nonunique

    experiment <- function(p1) {
      law <- c(.7*c(.75,.25), .3*c(1-p1,p1))
      target <- bounds(matrix(law,4),1.5)
      run <- function(i) {
        set.seed(510000+i)
        cells <- rmultinom(1,1566,law)
        boot <- bounds(rmultinom(1000,1566,cells/1566),1.5)
        lo <- quantile(boot[1,],.025,names=FALSE)
        hi <- quantile(boot[2,],.975,names=FALSE)
        c(lower_miss=lo>target[1],upper_miss=hi<target[2],
          covered=lo<=target[1] && hi>=target[2])
      }
      draws <- do.call(rbind,parallel::mclapply(1:2000,run,mc.cores=6))
      rates <- colMeans(draws)
      c(p1=p1,lower=target[1],upper=target[2],rates,
        mcse=sqrt(rates[[3]]*(1-rates[[3]])/nrow(draws)))
    }
    print(rbind(experiment(.30),experiment(.40)))

    ##       p1       lower upper lower_miss upper_miss covered        mcse
    ## [1,] 0.3 -0.05750000 0.180     0.0315     0.0305  0.9380 0.005392402
    ## [2,] 0.4  0.01916667 0.315     0.0340     0.0305  0.9355 0.005492711

To isolate the effect of the tie, we now fix the arm probability at 0.30
and draw 470 independent treated outcomes with success probability 0.40.
We hold all other quantities fixed. The upper endpoint has slope 1.35 to
the left of 0.40 and 0.7667 to its right. Consequently equal positive
and negative changes in the estimated success fraction have unequal
effects. We enumerate all 471 treated success counts to compute the
sampling bias and the mean bias estimate from the ordinary bootstrap.
Both expectations use the exact binomial probabilities.

    n_arm <- 470L
    count <- 0:n_arm
    fraction <- count/n_arm
    score <- upper(fraction, .3, 1.5)
    law <- dbinom(count, n_arm, .4)
    bias <- sum(law * (score-upper(.4,.3,1.5)))
    boot_bias <- vapply(fraction, function(p) {
      sum(dbinom(count,n_arm,p)*(score-upper(p,.3,1.5)))
    }, numeric(1))
    print(c(sampling_bias=bias, mean_bootstrap_bias=sum(law*boot_bias)))

    ##       sampling_bias mean_bootstrap_bias
    ##        -0.005255811        -0.002178389

For any unbiased success fraction at the tie, the downward bias equals
its mean absolute error times half the difference between the left and
right slopes. Here that multiplier is 0.291667. We check the identity
over sample sizes and report the bias in percentage points.

    check_bias <- function(n) {
      p <- .4
      k <- 0:n
      law <- dbinom(k,n,p)
      direct <- sum(law*(upper(k/n,.3,1.5)-upper(p,.3,1.5)))
      formula <- -(.7*(1.5-1/1.5)/2)*sum(law*abs(k/n-p))
      stopifnot(abs(direct-formula)<1e-12)
      c(n=n,bias_pp=100*direct)
    }
    print(t(vapply(c(47,470,4700),check_bias,numeric(2))))

    ##         n    bias_pp
    ## [1,]   47 -1.6654467
    ## [2,]  470 -0.5255811
    ## [3,] 4700 -0.1662873

We now estimate the treatment probability by the observed share among
1,566 people. We condition on both arms containing observations so both
endpoints are defined. For each treated count we enumerate its possible
success counts and compare the conditional mean estimated upper arm
bound with the population target. Averaging those conditional biases
over the binomial treatment count incorporates both sources of sampling
variation.

    n <- 1566L
    treated <- seq_len(n-1L)
    conditional_bias <- vapply(treated,function(m) {
      share <- m/n
      p <- .4
      k <- 0:m
      law <- dbinom(k,m,p)
      direct <- sum(law*(upper(k/m,share,1.5)-upper(p,.3,1.5)))
      shift <- (.3-share)*(.5*p)
      formula <- shift - (1-share)*(1.5-1/1.5)/2*sum(law*abs(k/m-p))
      stopifnot(abs(direct-formula)<1e-12)
      direct
    }, numeric(1))
    print(c(random_arm_bias_pp=100*weighted.mean(conditional_bias,dbinom(treated,n,.3))))

    ## random_arm_bias_pp
    ##         -0.5265292
