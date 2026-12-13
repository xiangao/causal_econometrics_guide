We examine the PAG marks and the role of temporal information in
`causal-discovery-latent.qmd` at R book commit `9068c14`. We ask which
marks follow from exact observed independences alone. We allow hidden
variables and assume no selection. We use the same eight-node generating
DAG as the chapter, with seed 2025 and X3 and X6 hidden. The smaller
comparison is [Colombo et al. (2012), Example
2](https://arxiv.org/pdf/1104.5617#page=17), with five observed
variables and two hidden roots.

## Two enumerations

We calculate each oracle table in the full DAG using `pcalg::dsep`. The
table contains one answer per pair and conditioning set. We pass only
the table and the number of observed variables to the Lean executable
built with `lake build pag`.

Lean constructs the skeleton, fixes the arrowheads forced by unshielded
colliders, and tries both values at each remaining endpoint. It checks
ancestry and computes separation by closing the query under parents and
propagating through surviving vertices and conditioned arrowheads. We
retain every completion matching the table. Theorems `searchComplete`
and `oraclePAG` prove that this procedure returns the full class and the
correct endpoint classification for a realizable table.

In R we start with three choices per edge, a directed edge in either
direction or a bidirected edge. We calculate directed reachability and
exclude any graph with an arrowhead at an ancestor of the other
endpoint. For every nonadjacent pair we enumerate simple paths. A path
is open if every internal noncollider is unconditioned and each collider
is an ancestor of a conditioning variable, allowing the collider itself.
We compare every legal conditioning set with the oracle. Adjacent pairs
have a direct path. Agreement with the table also ensures maximality,
since each nonedge has a separator.

               orientations   ancestral   equivalent   circles   heads   tails
  ---------- -------------- ----------- ------------ --------- ------- -------
  Book               59,049       7,659          722        14       6       0
  Example2              729         525            3         2       8       2

The first two columns count the R candidates before and after checking
ancestry. The third counts the matching graphs. We compared the sorted
list of complete endpoint matrices from Lean with the R enumeration and
checked for duplicates. The lists agreed exactly. The last three columns
count endpoint marks in the resulting PAG. We compared its entries with
oracle `pcalg::fci` version 2.7.12 using the default and
`selectionBias = FALSE`. Both runs gave the same marks as the
no-selection enumeration on both inputs.

## What can vary together?

The matrix follows the package convention. In row $i$, column $j$, 0
indicates no edge and 1, 2 and 3 denote a circle, arrowhead and tail at
$j$. The Lean representation marks the first argument. We transpose when
converting its output to an R matrix.

         X1   X2   X4   X5   X7   X8
  ---- ---- ---- ---- ---- ---- ----
  X1      0    0    0    2    2    2
  X2      0    0    1    0    0    0
  X4      0    1    0    2    2    2
  X5      1    0    1    0    1    1
  X7      1    0    1    1    0    1
  X8      1    0    1    1    1    0

For each pair the forward count is the number of compatible graphs with
an arrow from the first variable to the second. Reverse counts arrows in
the opposite direction. Each graph is counted once. We impose no
probability distribution on the graphs.

  pair          forward   reverse   bidirected
  ----------- --------- --------- ------------
  X2 and X4          98       526           98
  X1 and X7         361         0          361
  X4 and X7         459         0          263
  X7 and X8         190       190          342

## Additional temporal information

Suppose we know that X2 comes before X4. We exclude paths from X4 to X2.
For adjacent endpoints this amounts to requiring an arrowhead at X4. We
retain 196 graphs. The matrix of marks they share is

         X1   X2   X4   X5   X7   X8
  ---- ---- ---- ---- ---- ---- ----
  X1      0    0    0    2    2    2
  X2      0    0    2    0    0    0
  X4      0    1    0    2    2    2
  X5      1    0    3    0    1    1
  X7      1    0    3    1    0    1
  X8      1    0    3    1    1    0

Each of X5, X7 and X8 is separated from X2 given X4. If one of their
edges had an arrowhead at X4, conditioning on X4 would open a two-edge
collider path. All three edges must therefore have tails at X4. The mark
at X2 on the X2--X4 edge remains unresolved.

Now return to the full class and impose only that X7 comes before X8.
The 532 remaining graphs have the following orientations.

  pair          forward   reverse   bidirected
  ----------- --------- --------- ------------
  X7 and X8         190         0          342

The time restriction leaves both a directed and a bidirected edge
possible. Even a directed edge in the projection can coexist with hidden
confounding, as it does for this pair in the generating DAG. The
calculation concerns exact tests. For the sample of 2,000 observations
see the [separate comparison](chapter22-projection.md).
