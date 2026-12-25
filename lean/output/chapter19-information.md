We check whether the realized score products and fitted information
approach the same matrix. We then check the linear approximation and
interval for the adjusted treatment effect. We use the generator in
`data/gen_survival.R` at R book commit `9068c14` before it rounds age
and follow-up.

## Design

We draw independent subjects. Let $G=(\mathrm{age}-60)/10$ be standard
normal and $B$ an independent fair binary variable. We draw treatment
$A$ with probability $\operatorname{logit}^{-1}(-1+0.3G+0.4B)$. With
$X=(A,G,B)^\top$ and $\beta=(-0.4,0.3,0.3)^\top$, the event time
satisfies

$$
(0.11 T)^{1.4}=E\exp(-X^\top\beta).
$$

We draw $E$ and the dropout time independently of each other and the
covariates from exponential distributions with means 1 and 40. We
observe the earliest of failure, dropout and year 12. We record time $Y$
and failure status $\delta$. The conditional hazard ratio is
$\exp(-0.4)$.

## Population calculation

Write $u=(0.11t)^{1.4}$ and $r=\exp(X^\top\beta)$. The weight
$w_t=r\exp(-ur-t/40)$ includes survival to $t$, retention to $t$ and the
relative hazard. Put $m_t=E[w_t X]/E[w_t]$. Information per person is

$$
H=\int_0^{12} E[w_t(X-m_t)(X-m_t)^\top]\,du(t).
$$

We sum over treatment and sex. We integrate over standard normal age in
intervals of width two and use $t=12s^5$ to integrate time on
$0\le s\le 1$. Increasing Gauss--Legendre order from 32 to 64 and
widening the age range from ten to twelve standard deviations changed
the information entries and event fraction by at most 2.22e-16. This
checks numerical stability. It gives no rigorous error bound.

                   trt       decade          sex
  -------- ----------- ------------ ------------
  trt        0.1374766    0.0458646    0.0148198
  decade     0.0458646    0.6456132   -0.0065976
  sex        0.0148198   -0.0065976    0.1670126

The expected failure fraction is 0.67233. The treatment entry of
$H^{-1}$ is 7.529083. Its square root is 2.743918, giving an asymptotic
standard error of 0.070848 at 1,500 subjects.

## Sampling check

We use 1,000 new samples at each size. Seeds 202001 through 205000 cycle
through the three sizes in ascending order. We require distinct failure
times and a maximum absolute total score below $10^{-7}$ at the
solution. We use full risk sets and a Newton fit with all three
regressors.

For failure $i$ write $R_i=X_i-\bar X_\beta(Y_i)$, where the sample risk
mean weights subjects still under observation by their relative hazards.
We compare $Q_n=n^{-1}\sum_{\delta_i=1}R_iR_i^\top$, the negative
Hessian per person at $\beta$ and its fitted counterpart with $H$. We
also compare $\sqrt n(\hat\beta_A-\beta_A)$ with the treatment
coordinate of $H^{-1}\sum_{\delta_i=1}R_i/\sqrt n$. The first three
errors are root mean squared Frobenius distances. The last is a root
mean squared scalar difference.

  ----------------------------------------------------------------------------
       n        Event        Score   Information at          Fitted     Linear
             fraction     products            truth     information      error
  ------ ------------ ------------ ---------------- --------------- ----------
     500      0.67161      0.06662          0.06918         0.06906    0.28696

    1500      0.67244      0.03701          0.03980         0.03990    0.15589

    6000      0.67231      0.01908          0.01974         0.01972    0.08101
  ----------------------------------------------------------------------------

When we increased the sample size all four errors came down. For the
linear approximation we got a drop from 0.287 to 0.081 even after
multiplying by the square root of the sample size.

We report the standard deviation of the scaled treatment error and the
mean of $\sqrt n$ times the estimated standard error. We exponentiate
both Wald endpoints. Since the exponential is increasing, we check
coverage on the log scale.

       n   Scaled SD   Mean scaled SE   Coverage   Monte Carlo SE
  ------ ----------- ---------------- ---------- ----------------
     500     2.73749          2.76399      0.944          0.00727
    1500     2.85770          2.74900      0.941          0.00745
    6000     2.81926          2.74536      0.941          0.00745

We get closer to the quadrature answer for the scaled standard error
too. We miss 0.95 on the low side all three times but by less than two
Monte Carlo standard errors each time. Of course we haven’t proved
convergence this way. We used the chapter’s recording rule in the
separate [rounded-data study](chapter19-cox.md).