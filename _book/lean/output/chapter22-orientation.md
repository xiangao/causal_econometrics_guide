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

We put an arrow on each edge. We could point it either way or put an
arrowhead at both ends. Now suppose we can follow arrows from one end to
the other. We can’t have an arrowhead at the end we started from. We
used directed reachability in R to rule those graphs out. For a pair
with no edge we tried every simple path. To keep a path open we have to
leave the internal noncolliders out of the conditioning set and include
each collider or one of its descendants. We checked against the oracle
for every conditioning set we could use. For adjacent pairs we already
have a direct path. If we match the table we also have maximality since
we can separate every pair without an edge.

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

Suppose the first variable is X2 and the second X4. We count how many of
the compatible graphs have an arrow from X2 to X4 for the forward count
and how many have the opposite arrow for the reverse count. We do this
for each pair, counting each graph once. We haven’t assigned
probabilities to the graphs.

  pair          forward   reverse   bidirected
  ----------- --------- --------- ------------
  X2 and X4          98       526           98
  X1 and X7         361         0          361
  X4 and X7         459         0          263
  X7 and X8         190       190          342

## Additional temporal information

Say we know X2 came first. We can’t get from X4 to X2 following arrows.
Since they are adjacent we just have to put an arrowhead at X4. We have
196 graphs left. Here are the marks they have in common.

         X1   X2   X4   X5   X7   X8
  ---- ---- ---- ---- ---- ---- ----
  X1      0    0    0    2    2    2
  X2      0    0    2    0    0    0
  X4      0    1    0    2    2    2
  X5      1    0    3    0    1    1
  X7      1    0    3    1    0    1
  X8      1    0    3    1    1    0

Could we have an arrowhead at X4 on the edge to X5? Conditioning on X4
would open up the two-edge path between X2 and X5. Yet X4 separates
them. The same goes for X7 and X8. So we have to put tails at X4 on all
three edges. We still can’t tell what to put at X2 on X2–X4.

Let’s put all the graphs back in and just require X7 to come before X8.
We get 532 graphs with the following orientations.

  pair          forward   reverse   bidirected
  ----------- --------- --------- ------------
  X7 and X8         190         0          342

We could still put an arrowhead at both ends or just one. Even if we
knew the edge in the projection was directed we couldn’t rule out a
hidden confounder. In fact we put one in for this pair in the original
DAG. We assumed exact tests here. We give a [separate
comparison](chapter22-projection.md) for 2,000 observations.