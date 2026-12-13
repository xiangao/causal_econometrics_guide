We check step 5 of the PC algorithm in `causal-discovery.qmd` at R book
commit `9068c14`. We supply the exact skeleton and unshielded colliders.
We ask whether applying the three rules until no arrow changes returns
precisely the directions common to the compatible DAGs.

## The eight-node example

We regenerate the Gaussian DAG with `pcalg::randomDAG` and seed 2025.
The wrapper `code/pc_orientation.lean` reads row-major adjacency
matrices with one for an arrow from the row to the column. It extracts
adjacencies and unshielded colliders, calls the verified `arrows`
function and returns a matrix in the same convention. We compare all
entries with the directions established by `seededOrientationClass` in
`LatentDiscovery.lean`.

    from   to forced
  ------ ---- --------
       1    3 FALSE
       2    4 FALSE
       1    5 TRUE
       4    5 TRUE
       3    7 TRUE
       4    7 TRUE
       5    7 TRUE
       6    7 TRUE
       1    8 TRUE
       3    8 TRUE
       7    8 TRUE

X1--X3 and X2--X4 remain unoriented. X3 → X8 follows from X3 → X7 → X8.
These are population results. The fitted independence tests use a sample
of 2,000 observations and can make different decisions.

## Exhaustive comparison on five vertices

For each of ten unordered pairs, choose no edge or one of the two
arrows. We compute transitive closure in R and remove every graph in
which a vertex can reach itself by a nonempty directed path. We group
the remaining graphs by ten adjacency bits and thirty collider bits. A
collider bit requires two arrows into the middle vertex and no edge
between the outer vertices.

Within a group, we count each directed edge. It is forced precisely when
its count is the group size. We compare the resulting matrix with the
Lean output on one representative per group. The wrapper passes only the
shared information to the propagation rules.

  check                              count
  -------------------------------- -------
  Oriented graphs                    59049
  DAGs                               29281
  Equivalence classes                 8782
  Classes with triangles              6426
  Forced arrows over all classes     35960
  Largest class                        120
  Different output matrices              0

The comparison checks all 25 entries for every class, including absent
edges and the diagonal. The proof of completeness applies to any finite
number of vertices with a realizable collider list.

## From separation tests to the completed graph

We compute the graphical separation answers with `pcalg::dsep` on the
same seeded graph. We supply one answer for each unordered pair and each
subset of the other six vertices. We store the two endpoint orders
symmetrically. The Lean driver `code/pc_stable.lean` receives these
answers without the generating edges. It searches through level four,
the largest parent count, and feeds the stored separating sets to the
orientation algorithm. Both the skeleton and the directed entries agree
with the independently checked matrices.

For each conditioning set size, we also count the pairs still present at
the start of the level and the distinct eligible comparisons at either
endpoint. A pair can admit several separating sets. The table includes
eligible comparisons that a search may skip once it finds the first
witness.

        pairs   eligible   separating   removed
  --- ------- ---------- ------------ ---------
  0        28         28            9         9
  1        19        104            4         4
  2        15        130            0         0
  3        15        118            4         4
  4        11          5            0         0

Of the full 1,792 comparisons, 385 are eligible on the oracle path.
Level two removes no edges. Level three removes four. This is why a
stopping rule based solely on zero deletions can give the wrong
skeleton. The count of eligible comparisons is separate from the
realized calls of the fitted sample search.
