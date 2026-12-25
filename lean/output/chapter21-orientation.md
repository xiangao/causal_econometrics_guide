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

We still can’t tell which way to go for X1–X3 or X2–X4. For X3 and X8 we
can. Follow X3 → X7 → X8 and we see we need X3 → X8. We used the
population here. When we do the independence tests with our 2,000
observations we may get different answers.

## Exhaustive comparison on five vertices

How many graphs do we have to try? For each of ten pairs we can put in
an arrow either way or leave it out. We used transitive closure in R to
see if we could start anywhere and get back to the same vertex following
one or more arrows. We threw those graphs out. To group what was left we
used ten bits for the adjacencies and thirty for the colliders. We only
count a collider if both arrows point to the middle and the two ends
aren’t adjacent.

Take one group and count how often we get a given arrow. If and only if
we get it as many times as we have graphs we have to have that arrow. We
took one graph per group and checked the Lean answer against the
resulting matrix. The wrapper gives the propagation rules just what all
the graphs in the group have in common.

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

Suppose we stopped as soon as we didn’t drop any edges. We’d stop at
level two. But we drop four edges at level three so we would have the
wrong skeleton. We could make 385 of the 1,792 comparisons along the
oracle path. This is a different count from how many tests we actually
ran on the sample.