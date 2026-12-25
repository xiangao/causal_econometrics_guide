We check Equations 1 and 2 of `iv-rdd.qmd` and ask how much the
treatment effects can differ under one observed distribution. We
enumerate finite populations. The chapter's Gaussian example uses a
different design.

We draw assignment $Z$ independently of the treatment response type and
a fair binary variable $U$. Assignment has probability $p$. Compliers
take treatment exactly when assigned. They have share $c$. Always-takers
and never-takers each have share $(1-c)/2$. We observe treatment
$W=W(Z)$ and outcome $Y=Y(W)$.

For compliers we set $Y(1)=(1+U)/2$. We pair this outcome first with
$Y(0)=U$ and then with $Y(0)=1-U$. Always-takers have $Y(1)=1/2$ and
$Y(0)=1-t$. Never-takers have $Y(0)=1/2$ and $Y(1)=t$. We vary $t$ from
zero to one in eighths.

### What do we observe?

For each $p$ and $c$ we compare all twelve joint probabilities for
$(Z,W,Y)$ with those from the first pairing at $t=0$. We also recover
the complier probability of each outcome value under each treatment from
the observed contrasts. All 162 populations pass. The following table
gives the positive cells when $p=c=1/2$.

  Z   W   Y       Probability
  --- --- ----- -------------
  0   0   0             0.125
  0   0   0.5           0.125
  1   0   0.5           0.125
  0   1   0.5           0.125
  1   1   0.5           0.250
  0   0   1             0.125
  1   1   1             0.125

### What can vary?

We use assignment probabilities $1/8$, $1/2$ and $7/8$. In each
population we compare the Wald ratio with the ratio of covariances, the
ratio of weighted least-squares slopes with intercepts and the true mean
gain among compliers. We use exact population weights. The tolerance for
the fitted slopes and their ratio is $10^{-12}$.

    First stage       ITT   LATE   Minimum ATE   Maximum ATE
  ------------- --------- ------ ------------- -------------
          1.000   0.25000   0.25       0.25000       0.25000
          0.500   0.12500   0.25      -0.12500       0.37500
          0.125   0.03125   0.25      -0.40625       0.46875

With full compliance we know the population mean gain. In the first
pairing each person gains either $1/2$ or zero. In the second pairing
half lose $1/2$ and half gain one. Both give the same mean gain of
$1/4$.

With half the population complying, the table of observed probabilities
above allows a negative or positive population effect. At $t=0$ the
effect is $-1/8$. At $t=1$ it is $3/8$. We verify that the ATE increases
by $(1-c)t$ relative to the lower endpoint for every value of $t$ in the
grid. Lean proves attainability for every real $t$ in $[0,1]$.

We used [iv_binary.R](../code/iv_binary.R) to check the numbers. For the
proofs see
[BinaryIVLaw.lean](../oracle-clt/ProfileInference/BinaryIVLaw.lean) and
[BinaryIVPairing.lean](../oracle-clt/ProfileInference/BinaryIVPairing.lean).