How often do we cover both ends of the population interval if we set the
odds bound at 1.5 in advance? We draw people independently, treat with
probability 0.3 and use no covariates. A control succeeds with
probability 0.25. We tried 0.30 and 0.40 for the treated. Why these two
numbers? With 0.30 we have a unique quantile for the upper bound. With
0.40 we could use any number between zero and one inclusive for the
treated.

Say we get a one with probability p in an arm of probability e. Try zero
and one in the objective for the upper bound. We get the expression
below. To get the lower bound just do the same for the complement. We
can estimate the arm and success probabilities just by counting how many
people fall in each of four cells. We count again in each resample.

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

To see what the tie does we kept everything else fixed and drew 470
independent treated outcomes with success probability 0.40. We used 0.30
for the arm probability. Move the success fraction a little to the left
of 0.40 and we get a slope of 1.35 for the upper endpoint. Move it just
as far to the right and the slope is only 0.7667. We tried all 471
counts. We used the exact binomial probabilities both to calculate the
bias and to see how much bias the ordinary bootstrap would give us on
average.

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

Take any unbiased estimate of the success fraction at the tie. Multiply
its mean absolute error by half the difference in slopes, here 0.291667.
That’s how far down we are biased. We check this for different sample
sizes and give the bias in percentage points.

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

Now we have 1,566 people and we use the fraction treated to estimate the
treatment probability. We need somebody in each arm to have both
endpoints so we condition on this. Say we knew how many we treated. We
can try every possible number of successes among them and see how far
off we are on average for the upper arm bound. Then we average again
using the binomial probabilities for how many we treated. Now we have
allowed for both sources of sampling error.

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
