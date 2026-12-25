We check the derivatives of the two population effects and their paired
difference under the `npcausal2` distribution. We integrate over the
full rounded grid. There is no training sample. Two independent fair
binary covariates accompany independent uniforms on \[0,4\] and \[0,5\]
rounded to thousandths. Conditional on these covariates, treatment and
both potential outcomes are independent Bernoulli draws with the
logistic probabilities below. We observe the outcome for the assigned
treatment.

## Targets

We compute the marginal treated share and the two effects directly from
the propensity $p$ and the conditional arm means $g$ and $m$. We give
each boundary value of either rounded uniform half the mass of an
interior value.

``` r
truth <- function(w1,w2,w3,w4) {
  p <- plogis(-.4+.2*w2+.15*w3+(.2+.15*w2)*w4)
  b <- -1-.1*w1+.3*w2+.25*w3+(.2+.15*w2)*w4
  list(p=p,m=plogis(b),g=plogis(b+1))
}
grid <- function(calc) {
  mass <- function(k) c(.5,rep(1,k-1),.5)/k
  wt <- mass(5000)
  part <- function(j) {
    w4 <- (0:5000)/1000
    row <- function(i) {
      x <- truth(j%%2,j%/%2,i/1000,w4)
      calc(x$p,x$m,x$g,wt)
    }
    a <- vapply(0:4000,row,row(0))
    drop(a %*% mass(4000))
  }
  Reduce("+",parallel::mclapply(0:3,part,mc.cores=4))/4
}
target <- grid(function(p,m,g,w)
  c(share=sum(w*p),num=sum(w*p*(g-m)),ate=sum(w*(g-m))))
share <- target[["share"]]
att <- target[["num"]]/share
ate <- target[["ate"]]
print(c(share=share,ATT=att,ATE=ate,gap=att-ate),digits=10)
```

    ##          share            ATT            ATE            gap
    ##  0.65510063127  0.19619191306  0.20278532585 -0.00659341279

## Varying the observed law

At each profile we form the four joint probabilities of treatment and
observed outcome. For direction $s$, each cell gets a multiplier $1+ts$.
We recompute both regression means, the covariate mass, the treated
share and both targets. This moves the whole distribution. The
directions are the ATT influence function, the ATE influence function
and their difference. Their cross moments give the theoretical
derivatives. We check these against centered differences at two step
sizes.

``` r
sizes <- c(1000,10000,100000)
steps <- c(-.001,.001,-.0001,.0001,1/sqrt(sizes))
check <- function(p,m,g,w) {
  cell <- function(a,y) {
    u <- ((a-(1-a)*p/(1-p))*(y-m)-a*att)/share
    v <- g-m+a*(y-g)/p-(1-a)*(y-m)/(1-p)-ate
    rbind(u,v,u-v)
  }
  b <- list(p*g,p*(1-g),(1-p)*m,(1-p)*(1-m))
  scores <- list(cell(1,1),cell(1,0),cell(0,1),cell(0,0))
  direction <- function(k) {
    s <- lapply(scores,function(z) z[k,])
    moments <- Reduce("+",lapply(1:4,function(i) {
      weight <- w*b[[i]]*s[[i]]
      c(sum(weight),drop(scores[[i]] %*% weight))
    }))
    tilt <- function(t) {
      a <- b[[1]]*(1+t*s[[1]])
      b0 <- b[[2]]*(1+t*s[[2]])
      c1 <- b[[3]]*(1+t*s[[3]])
      d <- b[[4]]*(1+t*s[[4]])
      stopifnot(min(a,b0,c1,d)>0)
      treated <- a+b0
      all <- treated+c1+d
      diff <- a/treated-c1/(c1+d)
      c(sum(w*all),sum(w*treated),sum(w*treated*diff),sum(w*all*diff))
    }
    # Real and imaginary parts of the local one-subject transform at u = 1.
    # Accumulate the change from one to retain precision for large n.
    transform <- function(n) {
      Reduce("+",lapply(1:4,function(i) {
        x <- s[[i]]/sqrt(n)
        weight <- w*b[[i]]*(1+x)
        c(-2*sum(weight*sin(x/2)^2),sum(weight*sin(x)))
      }))
    }
    c(moments,as.vector(vapply(steps,tilt,numeric(4))),
      as.vector(vapply(sizes,transform,numeric(2))))
  }
  as.vector(vapply(1:3,direction,numeric(38)))
}
z <- matrix(grid(check),38,3)
labels <- c("ATT","ATE","gap")
D <- z[2:4,]
dimnames(D) <- list(labels,labels)
stopifnot(max(abs(z[1,]))<1e-12,max(abs(D-t(D)))<1e-12,
          max(abs(z[seq(5,29,4),]-1))<1e-12)
effect <- function(i) {
  a <- z[i+2,]/z[i+1,]
  b <- z[i+3,]/z[i,]
  rbind(a,b,a-b)
}
large <- (effect(9)-effect(5))/.002
small <- (effect(17)-effect(13))/.0002
print(D,digits=9)
```

    ##              ATT           ATE           gap
    ## ATT 1.0435378949 1.00446366229 0.03907423264
    ## ATE 1.0044636623 0.99506765143 0.00939601086
    ## gap 0.0390742326 0.00939601086 0.02967822178

``` r
print(c(coarse=max(abs(large-D)),fine=max(abs(small-D))))
```

    ##       coarse         fine
    ## 5.685462e-10 7.689308e-12

``` r
bound <- diag(small)^2/diag(D)
print(cbind(variance=diag(D),ratio=bound,SE_1000=sqrt(diag(D)/1000)),digits=8)
```

    ##        variance       ratio      SE_1000
    ## ATT 1.043537895 1.043537895 0.0323038372
    ## ATE 0.995067651 0.995067651 0.0315446929
    ## gap 0.029678222 0.029678222 0.0054477722

``` r
stopifnot(max(abs(small-D))<1e-6,max(abs(small-D))<max(abs(large-D)),
          max(abs(bound-diag(D)))<2e-6,
          max(abs(diag(D)-c(1.043538,.995068,.029678)))<1e-6)
```

Take a diagonal element, using the row for the target and the
corresponding column for the direction. Square the derivative we got
numerically and divide by the second moment of the score. We get back
the influence variance. In the last column of the second table we give
the standard error this implies for 1,000 independent observations. Here
we know the population. We still have to check the rates for the
nuisance fits.

## Local alternatives

For each target we use its own influence function as the score $s$. At
sample size $n$ the one-subject likelihood ratio is $1+s/\sqrt{n}$.
These steps were included in the grid calculation above. Let $v=E[s^2]$.
We check the second moment of the product likelihood and the
distribution of the oracle influence sum, centered for the moving
target. Its characteristic function at frequency one is

$$
\left\{E[(1+s/\sqrt{n})\exp(is/\sqrt{n})]\right\}^{n}
\exp\{-i\sqrt{n}(T_n-T_0)\}.
$$

Here $T_n$ is the population target under the local law. The scaled
target shift should approach $v$, and the characteristic function should
approach $\exp(-v/2)$. We check the complex modulus of the difference,
including the imaginary part. This calculation uses the oracle sum. It
leaves the nuisance fits out of the comparison.

``` r
v <- diag(D)
base <- c(att,ate,att-ate)
local_check <- function(j) {
  n <- sizes[j]
  delta <- sqrt(n)*(diag(effect(21+4*(j-1)))-base)
  i <- 33+2*(j-1)
  one <- complex(real=1+z[i,],imaginary=z[i+1,])
  shifted <- one^n * exp(-1i*delta)
  second <- exp(n*log1p(v/n))
  stopifnot(all(second<=exp(v)))
  data.frame(n=n,target=labels,second=unname(second),shift=unname(delta),
             shift_error=unname(abs(delta-v)),
             cf_error=unname(Mod(shifted-exp(-v/2))))
}
out <- do.call(rbind,lapply(seq_along(sizes),local_check))
print(out,digits=8,row.names=FALSE)
```

    ##      n target    second       shift   shift_error      cf_error
    ##  1e+03    ATT 2.8376998 1.042913677 6.2421752e-04 1.2793414e-02
    ##  1e+03    ATE 2.7035694 0.995067651 4.9960036e-15 5.5174741e-03
    ##  1e+03    gap 1.0301226 0.029540863 1.3735905e-04 2.7557326e-04
    ##  1e+04    ATT 2.8390896 1.043340500 1.9739491e-04 4.1357552e-03
    ##  1e+04    ATE 2.7047734 0.995067651 2.4868996e-14 1.8093136e-03
    ##  1e+04    gap 1.0301230 0.029634729 4.3493096e-05 8.7676108e-05
    ##  1e+05    ATT 2.8392288 1.043475473 6.2421752e-05 1.3167711e-03
    ##  1e+05    ATE 2.7048939 0.995067651 2.5979219e-14 5.7859941e-04
    ##  1e+05    gap 1.0301230 0.029664462 1.3759374e-05 2.7778338e-05

``` r
for(k in labels) {
  row <- out[out$target==k,]
  stopifnot(all(diff(row$cf_error)<0))
  if (k=="ATE") {
    stopifnot(max(row$shift_error)<1e-11)
  } else {
    stopifnot(all(diff(row$shift_error)<0))
  }
}
```

The ATE shift has a stronger check. Along its own influence direction,
both treatment arms have the same conditional mean score given the
covariates. The propensity therefore stays fixed. For every positive
tilt the standardized arm means are linear in the step, so the scaled
ATE shift equals its influence variance exactly. We check numerical
agreement to a tolerance of $10^{-11}$. The ATT and paired difference
have nonzero remainders on their respective paths. Their absolute shift
errors fall by about a factor of ten as the sample size increases from
1,000 to 100,000.
