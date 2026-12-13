# Potential gains for intervention d in group g.
gain <- function(d,g,a=0,b=0) {
  d+a*d*(g-d)+b*d*(g-d)*(1/12+(d-1.5)*(g-1.5))
}
population <- function(d,a=0) d+a*d*(1.5-d)

# Two-point Gauss-Legendre integration on [1,2]. For fixed d the gain
# is quadratic in g, so the rule is exact in real arithmetic.
check_doses <- function() {
  v <- seq(1,2,length.out=101)
  grid <- expand.grid(a=c(-1,0,1),b=c(-8,0,4,8))
  out <- lapply(seq_len(nrow(grid)),function(i) {
    a <- grid$a[i]
    b <- grid$b[i]
    aux <- function(d) (gain(d,1.5-1/sqrt(12),a,b)+gain(d,1.5+1/sqrt(12),a,b))/2
    # Symmetric differences are exact for the quadratic mean.
    avg <- (aux(1.75+1/8)-aux(1.75-1/8))/(1/4)
    # A symmetric five-point rule differentiates the cubic group response.
    t <- 1.5
    h <- 1/8
    fixed <- function(x) gain(x,t,a,b)
    local <- (fixed(t-2*h)-8*fixed(t-h)+8*fixed(t+h)-fixed(t+2*h))/(12*h)
    err <- c(baseline=max(abs(gain(0,v,a,b))),diagonal=max(abs(gain(v,v,a,b)-v)),
             population=max(abs(aux(v)-population(v,a))),avg=abs(avg-(1-2*a)),
             fixed=abs(local-(1-1.5*a-b/8)))
    stopifnot(max(err)<1e-12)
    err
  })
  apply(do.call(rbind,out),2,max)
}

dose_figure <- function(path) {
  d <- seq(1,2,length.out=501)
  png(path,width=1710,height=890,res=200,type="cairo",bg="white")
  on.exit(dev.off())
  par(mfrow=c(1,2),mar=c(3.8,3.7,2.4,1.1),oma=c(.2,.7,.5,.3),las=1,
      family="sans",mgp=c(2.1,.55,0),tcl=-.22,cex=.92,col.axis="#344052")
  blue <- "#166080"
  red <- "#B14721"
  axes <- function(title,y,label) {
    plot(d,y,type="n",xlim=c(1,2),ylim=c(.90,2.10),xaxs="i",yaxs="i",
         axes=FALSE,xlab="Assigned dose",ylab="")
    at <- seq(1,2,.25)
    abline(h=at,col="#E1E6EA",lwd=.8)
    axis(1,at=at)
    axis(2,at=at)
    title(main=title,adj=0,cex.main=1.07,col.main="#142B41")
    mtext(label,side=2,line=2.7,las=0,cex=.91)
    lines(d,d,col=blue,lwd=2.4)
    lines(d,y,col=red,lwd=2.4,lty=2)
  }
  axes("Ordinary trends",population(d,1),"Mean gain among all treated units")
  points(rep(1.75,2),c(1.75,population(1.75,1)),pch=16,col=c(blue,red),cex=.95)
  text(1.62,1.80,"Slope +1",col=blue,cex=.86)
  text(1.61,1.23,"Slope −1",col=red,cex=.86)
  legend("topleft",c("a = 0, b = 0","a = 1, b = 0"),lty=1:2,lwd=2.4,
         col=c(blue,red),bty="n",cex=.84)
  axes("Ordinary and strong trends",gain(d,1.5,b=8),"Mean gain in the group choosing 1.5")
  points(1.5,1.5,pch=16,col=red)
  text(1.57,1.78,"Slope +1",col=blue,cex=.86)
  text(1.74,1.39,"Slope 0",col=red,cex=.86)
  legend("topleft",c("a = 0, b = 0","a = 0, b = 8"),lty=1:2,lwd=2.4,
         col=c(blue,red),bty="n",cex=.84)
}

# Each replication shares the full panel across all gain surfaces, both
# radii and all sample sizes. The outcomes include a common trend and noise.
simulate_dose <- function(sizes=c(500,2000,8000,32000),reps=2000L,cores=4L) {
  target <- 1.75
  run <- function(i) {
    set.seed(63000L+i)
    nmax <- max(sizes)
    D <- ifelse(runif(nmax)<.5,0,runif(nmax,1,2))
    Y1 <- rnorm(nmax)
    common <- Y1+.3+rnorm(nmax)
    Y2 <- common+gain(D,D)
    stopifnot(identical(Y2,common+gain(D,D,1,0)),
              identical(Y2,common+gain(D,D,0,8)))
    change <- Y2-Y1
    one <- function(n) {
      k <- seq_len(n)
      ctr <- mean(change[k][D[k]==0])
      stopifnot(is.finite(ctr))
      distance <- abs(D[k]-target)
      cell <- function(r) {
        inside <- distance<r
        count <- sum(inside)
        gap <- if (count>0) mean(change[k][inside])-ctr else NA_real_
        c(count=count,gap=gap)
      }
      c(cell(n^(-1/3)),cell(1/n))
    }
    t(vapply(sizes,one,numeric(4)))
  }
  sims <- parallel::mclapply(seq_len(reps),run,mc.cores=min(6L,cores),mc.set.seed=FALSE)
  stopifnot(all(vapply(sims,is.matrix,logical(1))))
  summarize <- function(k) {
    tab <- do.call(rbind,lapply(sims,function(s) s[k,]))
    n <- sizes[k]
    rmse <- function(t) sqrt(mean((tab[,2]-t)^2))
    stopifnot(all(is.finite(tab[,2])))
    c(n=n,expected=n^(2/3),count=mean(tab[,1]),mean=mean(tab[,2]),
      ownRMSE=rmse(target),altRMSE=rmse(population(target,1)),
      narrowCount=mean(tab[,3]),empty=mean(tab[,3]==0),theory=(1-1/n)^n)
  }
  t(vapply(seq_along(sizes),summarize,numeric(9)))
}
