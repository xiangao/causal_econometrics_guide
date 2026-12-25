We check the adjusted Cox regression in `survival-causal.qmd` at R book
commit `9068c14`. We want to know how the software handles simultaneous
failures, how much rounding changes the fit, and how often the printed
interval covers the conditional treatment hazard ratio in repeated
samples.

## Design

We draw 1,500 independent people. Age $X$ is normal with mean 60 and
standard deviation 10. Sex $B$ is an independent fair binary variable.
We generate treatment $A$, event time $T$ and censoring time $C$ from

$$
\begin{aligned}
P(A=1\mid X,B)&=\operatorname{logit}^{-1}(-1+0.03(X-60)+0.4B),\\
\eta&=-0.4A+0.03(X-60)+0.3B,\\
T&=\frac{1}{0.11}\left(\frac{-\log U}{\exp(\eta)}\right)^{1/1.4},\\
C&=\min(D,12).
\end{aligned}
$$

Here $U$ is uniform on the unit interval and $D$ is exponential with
mean 40. We draw both independently of the predictors and of one
another. We record $Y=\min(T,C)$ and $\delta=1\{T\le C\}$. The CSV
rounds age and $Y$ to four decimals after determining status.

## What was tied?

Did we really have two people fail at exactly the same time? We ran the
generator again stopping just before writing the files. We got back
every entry in the CSV. For all four pairs of ties we found different
failure times before rounding. We give the times in years since entry.

    recorded      first     second
  ---------- ---------- ----------
      2.1546   2.154554   2.154634
      3.7735   3.773497   3.773532
      5.0481   5.048067   5.048082
      6.9990   6.999025   6.999032

Twice we have somebody withdraw just when somebody else fails. We count
both in the risk sum. We only count the person who fails in Efron’s
adjustment.

## Reconstructing the likelihood

We center age at 60. Within each risk set this subtracts the same
constant from every predictor. For $m$ failures at one time we compute
the weighted moments of $1$, $x$ and $xx^\top$ across everyone still at
risk. For each $k=0,\ldots,m-1$ we subtract $k/m$ of the corresponding
failure totals. Call the resulting sums $R_k$, $V_k$ and $M_k$. Breslow
uses $k=0$ in every term. Each moment uses weights $\exp(x^\top b)$.

We sum the failing predictors minus $\sum_k\log R_k$. The score
subtracts $\sum_k V_k/R_k$ from the sum of failing covariate vectors.
Observed information adds $M_k/R_k-(V_k/R_k)(V_k/R_k)^\top$ over all
terms. We solve by Newton iteration from zero. We use the inverse
information for the standard errors and exponentiate both limits of the
Wald interval.

                beta          se       ratio       lower       upper
  ----- ------------ ----------- ----------- ----------- -----------
  trt     -0.4014141   0.0715725   0.6693728   0.5817621   0.7701773
  age      0.0346985   0.0032264   1.0353075   1.0287812   1.0418753
  sex      0.2979900   0.0639005   1.3471483   1.1885658   1.5268894

We reran the book's `dgp` and `cox` chunks. The maximum difference from
cached coefficients, covariance and log likelihoods was 0. The Efron
solve took 4 updates. The smallest information eigenvalue was 184.98 in
the original units. We checked the null and fitted likelihoods, score
and covariance at each `coxph` fit. The last two columns compare
coefficients and standard errors after independent optimization. Entries
are maximum absolute discrepancies or, for the score, its largest
absolute component.

            loglik      score       covariance   coefficient   se
  --------- ----------- ----------- ------------ ------------- -----------
  Efron     6.366e-12   1.113e-06   2.602e-18    2.154e-09     3.166e-11
  Breslow   7.276e-12   1.113e-06   7.806e-18    2.154e-09     3.167e-11

At $b=(-0.31,0.026,0.26)$ we used a centered difference with step
$10^{-5}$ in direction $(1,0.07,-0.3)$. The directional derivative error
was 6.982e-09. The largest discrepancy between the negative score
derivative and the information times this direction was 3.317e-08.

## Separating two kinds of rounding from tie handling

We used Efron for the first four rows, rounding only the variable
indicated in the middle two. In the last row we rounded both and used
Breslow. We give the three coefficients on the log hazard scale and also
exponentiate the treatment coefficient in the last column.

  ----------------------------------------------------------------------------
              treatment        age             sex             HR
  ----------- ---------------- --------------- --------------- ---------------
  unrounded   -0.40142136754   0.03469815502   0.29798226025   0.66936795168

  ageOnly     -0.40142124886   0.03469813942   0.29798224444   0.66936803112

  timeOnly    -0.40141419129   0.03469852814   0.29799001935   0.66937275525

  recorded    -0.40141407261   0.03469851253   0.29799000354   0.66937283469

  Breslow     -0.40142370643   0.03469838148   0.29798962498   0.66936638610
  ----------------------------------------------------------------------------

## Repeated samples

We drew 1,000 fresh samples with seeds 192001 through 193000 using four
workers. We fit the original data and the rounded records on the same
draws. Each interval uses its own fitted information. We count coverage
of $-0.4$ on the log scale, equivalent to coverage of $\exp(-0.4)$ after
exponentiation. The last column gives the Monte Carlo standard error of
the coverage estimate.

                   mean        sd    meanSE   coverage      mcse
  ---------- ---------- --------- --------- ---------- ---------
  raw          -0.40421   0.07468   0.07104      0.927   0.00823
  recorded     -0.40421   0.07468   0.07104      0.927   0.00823
  Breslow      -0.40421   0.07468   0.07104      0.927   0.00823

How much did rounding matter? In the first row we took the difference in
the log hazard ratios after and before rounding using Efron both times.
Then we kept the rounding and subtracted Efron from Breslow. For each
row we report the average and standard deviation of the paired
differences, the Monte Carlo standard error of the average and the
largest absolute difference.

             mean         sd          mcse        maxAbs
  ---------- ------------ ----------- ----------- -----------
  rounding   -9.174e-08   6.196e-06   1.959e-07   2.530e-05
  ties       2.686e-06    5.591e-06   1.768e-07   2.963e-05

## How stable was the coverage estimate?

The initial 1,000 samples gave lower coverage than expected. After
seeing that result, we used the package solver `survival::coxph.fit`
with Efron ties on the rounded records from the same 1,000 seeds. We
then added 9,000 fresh samples (seeds 193001 through 202000) without
changing the design or interval. We report the extension separately.

                     n       mean        sd    meanSE   coverage      mcse
  ------------ ------- ---------- --------- --------- ---------- ---------
  initial         1000   -0.40421   0.07468   0.07104    0.92700   0.00823
  additional      9000   -0.40104   0.07023   0.07101    0.95289   0.00223
  full           10000   -0.40135   0.07069   0.07101    0.95030   0.00217

We checked the two solvers on the first 1,000 samples. At most we got a
difference of 1.622e-08 for the log hazard ratio and 2.837e-10 for its
standard error. Every time we covered with one we covered with the other
and vice versa.

Would we get the same coverage with a larger sample? Even consistency
wouldn’t tell us. Also, we assumed diffuse failure times in the proof of
strong consistency. If we keep rounding to the same number of places we
can have positive probability at one time. Here we have checked just
this generator at this sample size.

We used R 4.6.2 and survival 3.8.13.
