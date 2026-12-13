We check the simulation, FCI and RFCI sections of
`causal-discovery-latent.qmd` at R book commit `9068c14`. We ask which
errors come from the set of tests the search considers and which come
from the answer to a test.

## Design

We reproduce the eight-variable linear Gaussian DAG with independent
standard normal disturbances, seed 2025, edge probability 0.35 and
coefficient range $[0.25,1]$. We draw 2,000 observations and hide X3 and
X6. For each observed pair we enumerate all subsets of the remaining
variables and use `pcalg::dsep` in the full graph. We store one result
per unordered pair and conditioning set. We use four workers for this
step.

We supply `pcalg` version 2.7.12 with either the exact table or the
chapter's Gaussian tests at level 0.01. The exact test returns one for
separation and zero otherwise. We also run two graphs from [Colombo et
al. (2012), Example 2](https://arxiv.org/pdf/1104.5617#page=17) with
exact tests. We run the initial stable skeleton search separately. The
FCI and RFCI counts already include their own initial searches.

  input         search      calls   wrong   edges   extra   missed
  ------------- --------- ------- ------- ------- ------- --------
  Book oracle   initial       167       0      10       0        0
  Book oracle   FCI           211       0      10       0        0
  Book oracle   RFCI          167       0      10       0        0
  Book sample   initial       129       3       7       0        3
  Book sample   FCI           165       3       7       0        3
  Book sample   RFCI          138       3       7       0        3
  Example 2     initial        80       0       7       1        0
  Example 2     FCI           140       0       6       0        0
  Example 2     RFCI           88       0       7       1        0
  Extra root    initial        80       0       7       0        0
  Extra root    FCI           140       0       7       0        0
  Extra root    RFCI           88       0       7       0        0

Calls count repeated queries. A wrong answer is a decision that
disagrees with graphical separation. We count an edge as extra if any
observed set separates the endpoints. We count a missing edge when no
observed set separates them.

## The book simulation

The exact table contains 35 separations and 205 connections. X6 is a
root with only one child. Dropping X6 and its arrow to X7 preserves all
240 results. Write $d$ for the coefficient on that arrow. Replacing the
disturbance of X7 by $\epsilon_7+d\epsilon_6$ raises its variance from 1
to 1.881349. It remains independent of the other retained disturbances.
The maximum absolute change in the observed covariance after this
substitution was 0 in our calculation.

All three searches made exactly the following erroneous decisions on the
sample.

  x    y    given            p
  ---- ---- ------- ----------
  X1   X7   X5        0.152781
  X5   X8   X1 X7     0.180842
  X4   X8   X1 X7     0.117823

All three occurred during the initial search. The remaining seven edges
are exactly the direct adjacencies between observed nodes. Every
adjacency added by marginalization is missing. FCI and RFCI agree at all
fourteen fitted endpoints. Both report bidirected edges between X4 and
X5 and between X4 and X7. The full DAG contains arrows from X4 to both
variables. With exact tests, both procedures recover all ten
adjacencies.

## A difference that persists with exact tests

The five observed variables in Example 2 have arrows from X3 to X2 and
X4, from X2 to X5 and from X4 to X1. A hidden root points to X1 and X2.
Another points to X4 and X5. To get the last graph we add a third hidden
root that points to X1 and X5.

Only one of the 80 observed queries changes. X1 and X5 are separated
given X2, X3 and X4 in the first graph. The added root opens a path for
every observed conditioning set. The [Lean
proof](../CausalEconometricsLean/MAGExample.lean) checks necessity and
sufficiency of the three-variable separator and the loss of separation.

The initial search has already removed the edges from X3 to X1 and X5
before it can try a set of size three. FCI tests all three variables
together and removes X1--X5 only in the first graph. RFCI makes exactly
the same ordered calls and receives the same answers in both graphs. It
returns a bidirected X1--X5 in both. Thus this RFCI edge alone cannot
establish that every observed adjustment set leaves a path open. The two
graphs have different FCI skeletons.
