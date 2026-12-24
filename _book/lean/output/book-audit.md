We compare the local R manuscript with the reader and ask Lean which
axioms support each named theorem. We include declarations written as
`theorem` or `lemma` at the start of a line in the project sources. We
exclude private helpers as separate entries. Lean follows dependencies
through private helpers when checking a public result.

We first run `lake build` and `lake build pag` at the project root and
`lake build` in `oracle-clt`. To repeat the audit, render
`report/book-audit.Rmd` to the output directory after these builds. The
[audit code](../code/verify_book.R) uses the two pinned toolchains. It
aborts if any declaration is missing, repeated or depends on an axiom
outside the three shown below.

  library       theorems   propext   Classical.choice   Quot.sound
  ----------- ---------- --------- ------------------ ------------
  companion         3452      3451               3445         3446
  main              1085      1002                973          995
  pag                  2         2                  1            2

Each axiom column counts uses across theorems. A theorem can use several
axioms or none. The `pag` row covers two lemmas about the graph
executable's cached comparisons. The [theorem
inventory](proof-inventory.csv) gives all 4,539 entries.

## Manuscript

We check the 23 numbered chapters and package appendix in the local R
checkout at aaff662 with local manuscript changes. We match filenames in
Quarto order and count each labeled display, including multiple displays
on the same line. The [source inventory](chapter-inventory.csv) records
the individual labels. There are 161 labeled displays.

  section    manuscript                               displays
  ---------- -------------------------------------- ----------
  1          identification.qmd                             13
  2          causal-estimands.qmd                            5
  3          graphs-identification-estimation.qmd            3
  4          smoking-cessation-graphs.qmd                    1
  5          sensitivity-analysis.qmd                        4
  6          estimation.qmd                                 12
  7          matching.qmd                                    1
  8          nonparametric.qmd                               9
  9          heterogeneous-effects.qmd                       5
  10         continuous-treatments.qmd                       7
  11         bayesian-causal.qmd                             1
  12         did.qmd                                        18
  13         did-continuous.qmd                             13
  14         iv-rdd.qmd                                     11
  15         shift-share-iv.qmd                              8
  16         recentered-instruments.qmd                      8
  17         poisson-iv.qmd                                 15
  18         g-methods.qmd                                   2
  19         survival-causal.qmd                             4
  20         mediation.qmd                                  16
  21         causal-discovery.qmd                            5
  22         causal-discovery-latent.qmd                     0
  23         graph-to-estimate.qmd                           0
  Appendix   package-ecosystem.qmd                           0

Display counts measure the manuscript's structure. A display may be a
definition or assumption, and one proof may use several displays. The
[reader](../CausalEconometrics.html) explains which statements are
proved, the conditions they require and where the evidence comes from
numerical checks.

## What we checked against the manuscript

The axiom check cannot tell us whether a hypothesis already contains the
conclusion. We inspected two cases separately. In Chapter 14,
[Prediction](../oracle-clt/ProfileInference/RichIVSampling.lean) assumes
a vanishing empirical propensity error.
[RichIV.consistent](../oracle-clt/ProfileInference/RichIVConsistency.lean)
derives a positive denominator eventually and convergence of the
weighted ratio. The fixed forest in the example has no such error
guarantee.

In Chapter 23,
[checked500](../oracle-clt/ProfileInference/BackdoorSolver.lean) derives
the percentile limit if the probability of failing the design and score
checks tends to zero for each resample. We check the observed resamples
and examine the default deviance rule
[separately](chapter23-backdoor.md). Neither a clean axiom inventory nor
a small residual on those samples proves the required probability limit.

The SHA-256 checksums below identify the two manuscript files used for
this comparison. Changes to prose can leave counts and labels unchanged.

-   `iv-rdd.qmd` ---
    `ede1be5e5d1224a383fa8c3e377ff0c37273d743dabbb771b717a7499809f921`
-   `graph-to-estimate.qmd` ---
    `3fb6e0880222308652d92d599523e4590dadbd134c8bd13b2e632dc02f134fb6`
