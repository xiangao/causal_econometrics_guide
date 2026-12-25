We check equations 1 through 14 of `mediation.qmd` at R book commit
`9068c14`. We want to know why the three controlled estimates agree in
this sample, when augmentation corrects a wrong model, and how reversing
the order changes the direct and indirect components.

## Two linear paths

We replay the chapter's first two chunks. The exposure $X$ and both
errors are independent standard normal draws. With 10,000 people we set
$M=0.5X+\epsilon_2$ and $Y=0.3X+0.7M+\epsilon_1$. We compare the
structural equation fit to the cache and to three regressions with
intercepts. The total path is the slope on $X$ when we omit $M$.

                   a          b          c        bc      total
  ------- ---------- ---------- ---------- --------- ----------
  truth     0.300000   0.700000   0.500000   0.35000   0.650000
  fit       0.285582   0.699006   0.510954   0.35716   0.642742

The fitted total agrees with the treatment-only slope to within
$10^{-8}$. Changing the mediator slope to 1.1, the direct slope to 0.1
and the outcome error to $\epsilon_1-0.4\epsilon_2$ changed individual
outcomes by at most 1.78e-15. The opening graph has no direct arrow from
treatment to outcome. The [proposed patch](chapter20-mediation.patch)
adds the arrow and moves the mediator off its line.

## Binary design

We draw 5,000 independent people with two independent standard normal
covariates. Write $s(u)=(1+\exp(-u))^{-1}$. We sample treatment,
mediator and outcome sequentially from Bernoulli distributions with
probabilities

$$
\begin{aligned}
p_A &= s(-1+W_1/2),\\
p_M(a) &= s(-2+a/2+W_2/3),\\
q(a,m) &= s(-1+a-m/2+(W_1+W_2)/3).
\end{aligned}
$$

The controlled effect is the mean of $q(1,m)-q(0,m)$. The table compares
population integration to the chapter's seed 1234. For $\mu_{ac}$ we
average $q(a,1)p_M(c)+q(a,0)(1-p_M(c))$ over both covariates. We use the
chapter's additional interactions in the nested regressions.

                     mu00       mu01       mu10       mu11
  ------------ ---------- ---------- ---------- ----------
  population     0.267226   0.261535   0.485459   0.477943
  sample         0.262459   0.255425   0.509913   0.500152

                                    direct    indirect      total
  ----------------------------- ---------- ----------- ----------
  Population, treatment first     0.218233   -0.007516   0.210717
  Population, mediator first      0.216408   -0.005691   0.210717
  Sample, treatment first         0.247454   -0.009760   0.237693
  Sample, mediator first          0.244728   -0.007034   0.237693

We use product Gauss--Hermite quadrature. Raising the order from 40 to
64 changed the calculated quantities by at most 3.33e-16. This is a
numerical stability check. The population $\mu_{10}$ is 0.485459, which
rounds to 0.485 at three decimal places. In the sample, moving treatment
second changes the direct component by -0.002726 and the indirect
component by the opposite amount. The code checks the product formula
for this change in both calculations.

## Repeated samples

We keep the same design, use seeds 206001 through 206400 and fit every
estimator to the same sample in each replication. The chapter gives no
seed schedule for its 400 replications. These are new draws. We use four
workers and check convergence and rank. We rerun chunks `med3` through
`med6` on the original seed, compare the inputs and targets to the R
caches, and check independent design-matrix fits against the original
estimates to within $10^{-9}$.

Let’s hold the mediator at zero. For g-computation we need the outcome
regression, for IPW the treatment and mediator regressions and for AIPW
all three. We tried using just the sample mean for the outcome
regression and just the fraction at zero for the mediator probability.
We did this one at a time and then together. We kept the treatment
specification right throughout.

                        limit   seed1234      mean        SD      MCSE
  ----------------- --------- ---------- --------- --------- ---------
  G-computation       0.22167    0.25155   0.22272   0.01583   0.00079
  IPW                 0.22167    0.25531   0.22264   0.01734   0.00087
  AIPW                0.22167    0.25543   0.22258   0.01733   0.00087
  Pooled outcome      0.22167    0.25527   0.22263   0.01732   0.00087
  Pooled mediator     0.22167    0.25667   0.22269   0.01718   0.00086
  Both pooled         0.21154    0.24401   0.21254   0.01675   0.00084

The controlled effects are 0.221665 at zero and 0.190871 at one. The
original g-computation estimate is 1.89 simulation standard deviations
above the population value. IPW and AIPW have correlation 0.9933 across
draws. Agreement on one sample gives little information about their
common sampling error.

With both regressions pooled, the limit changes even though the
treatment model remains correct. Write $\bar q=E[Y]$ and
$\bar p=P(M=0)$. In arm $a$ the limiting bias is

$$
E\left[\left(1-\frac{1-p_M(a)}{\bar p}\right)
       \{\bar q-q(a,0)\}\right].
$$

Subtracting the arm-zero bias from the arm-one bias gives -0.010126. We
computed the limit from the generating probabilities independently of
the repeated fits. The paired difference between the fully pooled and
original AIPW estimates averaged -0.010044 with Monte Carlo standard
error 0.000129.

               direct    indirect      total
  -------- ---------- ----------- ----------
  target     0.218233   -0.007516   0.210717
  mean       0.219250   -0.007629   0.211622
  SD         0.015582    0.002516   0.015311

Why do we lose some of the direct effect when we let the mediator
change? Treatment raises the chance of getting one for the mediator.
Going from zero to one lowers the probability of the outcome for any
pair of covariates in our model.