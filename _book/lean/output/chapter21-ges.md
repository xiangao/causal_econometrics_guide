We check equation 4 and the two phases of GES in `causal-discovery.qmd`
at R book commit `9068c14`. We use the chapter's seed 2025, eight
variables, edge probability 0.35 and independent standard Gaussian
errors. Each nonzero edge coefficient lies between 0.25 and 1. We take
one sample of 2,000 rows. We also compute the population covariance
directly from the generating coefficients. This separates sampling error
from the effect of the BIC penalty.

## Checking every comparison

For each of the 28 pairs we try all 64 subsets of the other six
variables. We use `pcalg::dsep` on the generating graph to identify the
nulls. We invert the covariance on the queried variables and controls to
calculate the partial correlation. All 340 graphical nulls have absolute
population partial correlation below $10^{-10}$. Every other comparison
exceeds that tolerance. The smallest nonzero absolute value is
0.000931801 for X3 and X7 given X4, X6 and X8, with or without X2.

For each direction we subtract the two local scores returned by
`GaussL0penObsScore` in `pcalg` version 2.7.12. Over all 3,584 directed
comparisons the largest absolute difference between this change and
$-[n\log(1-r^2)+\log n]/2$ was 3.18e-12.

## Comparing the searches

Starting at the empty graph, we enumerate representatives of each
visited class by reversing covered edges. We examine all insertions that
preserve acyclicity, then all deletions in the second phase. Each move
takes the largest positive change. The table counts insertions and
deletions along this path. For each row we also ran the classic two
phases and the default search with turning in `pcalg::ges`. All three
searches returned the same class on each input.

  input                   n   missed   false   added   deleted recovered
  ------------ ------------ -------- ------- ------- --------- -----------
  Sample              2,000      151       0      14         0 FALSE
  Population          2,000      150       0      15         0 FALSE
  Population         10,000       62       0      17         3 FALSE
  Population        100,000       14       0      18         7 TRUE
  Population      1,000,000        2       0      18         7 TRUE
  Population     19,322,434        2       0      18         7 TRUE
  Population     19,322,435        0       0      18         7 TRUE

Say we turned down an addition. We count a miss if the population
partial correlation is nonzero. If we accepted it we count a false
addition if that correlation is zero. We use all 1,792 comparisons for
both counts. To say we recovered the graph we require the same skeleton
and unshielded colliders as in the DAG we used to generate the data.

For the population rows we hold the covariance fixed and vary only the
sample size used in BIC. To supply those moments to the package we stack
positive and negative copies of the scaled Cholesky rows. Their mean is
zero and their second moment is the generating covariance. With $m=16$
synthetic rows we set the penalty per edge to $m\log(n)/(2n)$. This
multiplies every target score difference by $m/n$, preserving the
ranking and sign of all moves.

Even with exact moments the penalty at 2,000 leaves us outside the
generating class. At 100,000 the search recovers it while still missing
14 comparisons. Solving $\log(n)/n<-\log(1-\rho_{\min}^2)$ for the
weakest signal gives 19,322,435 as the first integer $n\ge 3$ with every
sign correct at the population covariance. We checked both adjacent
integers. This is a sufficient condition for every improving path. It
gives no guarantee for a random sample of that size.
