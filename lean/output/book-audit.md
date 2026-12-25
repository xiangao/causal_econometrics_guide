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

How many labeled displays are there? We used the R book at aaff662 with
the local changes to the manuscript. Reading the files in Quarto order
we counted the labeled displays in the 23 numbered chapters and in the
appendix on packages. We got 161. If two displays occur on the same line
we counted both. We list each label in the [source
inventory](chapter-inventory.csv).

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

Why can’t we use 161 as the denominator in calculating the fraction
proved? Some of the displays give definitions and some give assumptions.
Also, we may use several of them in one proof. In the
[reader](../CausalEconometrics.html) we give the assumptions for each
result and indicate what we proved and what we checked numerically.

## What we checked against the manuscript

Could we have assumed what we wanted to prove? Checking the axioms would
miss this. We went back to two of the proofs. In Chapter 14 we assume in
[Prediction](../oracle-clt/ProfileInference/RichIVSampling.lean) that
the empirical propensity error goes to zero. From this and the other
hypotheses we show in
[RichIV.consistent](../oracle-clt/ProfileInference/RichIVConsistency.lean)
that eventually the denominator is positive and that the weighted ratio
converges. We don’t know that the error goes to zero for the fixed
forest we used.

In Chapter 23 suppose that for each resample the probability of failing
either the design check or the score check goes to zero. Then we get the
percentile limit in
[checked500](../oracle-clt/ProfileInference/BackdoorSolver.lean). We can
check our particular resamples. We also look at the default deviance
rule [separately](chapter23-backdoor.md). How would we know the
probability goes to zero? Even with the axiom check and small residuals
in these samples we still need an argument for this.

We could change what we say about an equation and keep its label. To
tell just which two manuscript files we used, we give their SHA-256
checksums below.

-   `iv-rdd.qmd` ---
    `ede1be5e5d1224a383fa8c3e377ff0c37273d743dabbb771b717a7499809f921`
-   `graph-to-estimate.qmd` ---
    `3fb6e0880222308652d92d599523e4590dadbd134c8bd13b2e632dc02f134fb6`
