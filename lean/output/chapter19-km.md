We check the five-year gain in restricted mean survival time (RMST). We
separate the effect of capping treatment weights from variation across
samples. We then check the treatment of withdrawals at tied times and at
the administrative cutoff.

We draw 1,500 independent people. Standardized age
$X=(\mathrm{age}-60)/10$ is standard normal. Sex $B$ is an independent
fair binary variable. For treatment $A$, event time $T$ and censoring
time $C$ we use

$$
\begin{aligned}
P(A=1\mid X,B)&=\operatorname{logit}^{-1}(-1+0.3X+0.4B),\\
P(T>t\mid A,X,B)&=\exp\{-(0.11t)^{1.4}\exp(-0.4A+0.3X+0.3B)\},\\
C&=\min(D,12),\quad D\sim\operatorname{Exp}(1/40).
\end{aligned}
$$

Dropout is independent of the other draws. We record the smaller time
and an indicator for $T\le C$, then round time and age to four decimals
for the CSV. We compare treated minus control throughout.

## Which population enters each arm?

Write $p_a=P(A=a\mid X,B)$. An uncapped inverse weight leaves mass
$p_a/p_a=1$ at each profile. Capping at $c$ leaves $\min(1,cp_a)$. We
normalize separately by arm. For a crude comparison the retained
fraction is $p_a$. Censoring remains independent under all three changes
of measure.

For the unrounded generator we solve $\sum_a E[p_a\,1\{p_a<1/c\}]=0.01$.
The pooled population cutoff is 4.9543. We integrate over sex and
standardized age from $-10$ to $10$, splitting at each change in slope.
For time we substitute $t=5u^5$. Raising the Gauss--Legendre order from
48 to 80 changes the reported inputs by at most 1.51e-14. This checks
numerical stability. It gives no certified error bound.

  --------------------------------------------------------------------------------------------------------
               control.risk   treated.risk    riskDiff   control.rmst   treated.rmst       gain     diff12
  ---------- -------------- -------------- ----------- -------------- -------------- ---------- ----------
  crude            0.392201       0.314532   -0.077669       4.099224       4.293857   0.194634   0.090487

  capped           0.403328       0.295828   -0.107499       4.070264       4.339171   0.268907   0.126956

  uncapped         0.403328       0.294959   -0.108369       4.070264       4.341189   0.270925   0.128504
  --------------------------------------------------------------------------------------------------------

Risk and RMST refer to five years. The last column is the survival
difference at 12 years. The model puts both risk factors more often in
the treated group. Capping reduces the contribution of treated people
with low treatment probability. The five-year population gain falls by
0.002018 years relative to full weighting.

## What did the book sample show?

We replayed `data/gen_survival.R` through creation of the table and
matched every CSV entry. We reran `dgp`, `km`, `rmst`, `rmst-ipw` and
`ipcw` from `survival-causal.qmd` at R book commit `9068c14`. The
maximum change from the cached quantities checked in `km_book` was 0. We
added an uncapped fit. The table gives the three contrasts evaluated on
the recorded data.

                    risk       rmst     year12
  ---------- ----------- ---------- ----------
  crude        -0.074372   0.203435   0.095152
  capped       -0.099067   0.275274   0.127678
  uncapped     -0.099062   0.277569   0.129817

We compared every distinct time, risk set, event mass, withdrawal mass
and survival value with `survfit`. The largest survival discrepancy was
1.67e-15. The year-five risk contrasts here use product limits. The
chapter's later IPCW calculation fits a Cox censoring model and
normalizes the contributions separately.

## How large is the change across samples?

We drew 1,000 independent samples from the unrounded generator, using
seeds 191001 through 192000 and four workers. Each sample refits the
logistic model and recomputes the pooled percentile. We compare the
five-year gains on the same people. The paired row subtracts the
uncapped gain from the capped gain within each sample. The last column
gives the Monte Carlo standard error of the mean.

                  target        mean         sd       mcse
  ---------- ----------- ----------- ---------- ----------
  crude         0.194634    0.195161   0.077009   0.002435
  capped        0.268907    0.270120   0.074653   0.002361
  uncapped      0.270925    0.272227   0.074618   0.002360
  paired       -0.002018   -0.002108   0.002222   0.000070

## Which withdrawal weight reproduces Kaplan--Meier?

With $r$ at risk, $d$ events and $k$ withdrawals, update event survival
by $1-d/r$ and censoring survival by $1-k/(r-d)$, skipping the second
update when $k=0$. Divide each event mass by censoring survival just
before its time. Subtract the cumulative adjusted mass divided by
baseline weight from one. The largest discrepancy from Kaplan--Meier
across the six curves was 4.44e-16.

In this example 10 units of weight enter, two fail and three withdraw
together. One of the remaining five fails next. Using $r$ in both
updates gives the last column.

    time   risk   events   censors   survival   ipcw      wrong
  ------ ------ -------- --------- ---------- ------ ----------
       1     10        2         3       0.80   0.80   0.800000
       2      5        1         0       0.64   0.64   0.657143
       3      4        0         4       0.64   0.64   0.657143

The CSV tie through year five is between two control subjects. The
original withdrawal precedes the event. Rounding produces the shared
time.

     row       exact   recorded   event
  ------ ----------- ---------- -------
    1339   0.8993570     0.8994       0
    1388   0.8994429     0.8994       1

## Can we observe survival at 12 years?

An event wins an exact tie. A person censored at 12 therefore survived
past 12. In this sample the original times confirm that interpretation
for all 253 such records (152 control and 101 treated). Nobody was
followed beyond 12. The probability of remaining observable up to the
cutoff is $\exp(-12/40)=0.740818$. Requiring observation strictly beyond
the cutoff would discard every known survivor there. Nobody exited
exactly at five, so the choice leaves the chapter's five-year
classification unchanged.

The code uses R 4.6.2, survival 3.8.13 and statmod 1.5.2.
