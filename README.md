# Introduction to Causal Econometrics with Observational Data

A Quarto book covering causal inference methods for observational data, by Xiang Ao (HBS). Mirrors the structure of the companion Julia book `causal_econometrics_julia`.

## Topics

1. **Identification** — potential outcomes, ATE/ATT/ATU, unconfoundedness, overlap, SUTVA; DAGs/ADMGs, backdoor and Pearl–Shpitser identification; applied NHEFS smoking-cessation case study
2. **Estimation** — regression adjustment, IPW, AIPW, IPWRA; influence-function-based methods, SuperLearner, TMLE, DoubleML
3. **Designs** — Difference-in-Differences (TWFE, staggered/ETWFE, Goodman–Bacon, synthetic control, synthetic DiD); DiD with a continuous treatment (two-period dose response under parallel and strong parallel trends, Wooldridge's heterogeneous-slopes ETWFE, Walmart replication); IV and regression discontinuity (LATE, control function, sharp/fuzzy RDD); IV in Poisson with fixed effects (continuous and binary endogenous variables); shift-share IV (Bartik, Rotemberg weights); recentered formula instruments (expected instrument from the shock design, recentered Bartik on the ADH China shock, deworming spillovers)
4. **Mediation** — classical mediation, CDE, natural effects (NIE/NDE), interventional effects (IIE/IDE)
5. **Causal Discovery** — PC and GES for observed-only systems; FCI and RFCI when latent confounders are present; a survey-weighted real-data example on PISA 2022 (background-knowledge tier orientation, bootstrap edge stability)
6. **Appendix** — R package ecosystem map

## Writing style

Chapters are written in a direct, conversational voice: state the question, show the
equation or example, then say what the result means. Headings are sentence case and
descriptive — the canned "The Problem" / "The Solution" / "Key Takeaways" template is
not used, and an ordinary explanation is written as prose rather than a list of bold
labels. Tightening prose must not make a claim stronger or more general than the
algebra, code or evidence supports. The full convention is in `CLAUDE.md`.

## Proof notes and corrections

The [Lean reader](lean/CausalEconometrics.html) links each chapter to the assumptions, proofs and R checks. We incorporated 14 corrections in Chapters 13, 17–20, 22 and 23 from the companion project at `7d995aa`. The patches in [lean/output](lean/output) and the original replication reports use the manuscript at `9068c14` as their baseline. The seven chapter sources were identical at `28f0115`.

The first-entry analysis in Chapter 13 now aggregates the covariance matrix on both axes. In Chapter 17 the residual test checks the conditional mean and the approximation bound concerns the log correction. Chapters 18 and 20 specify how probability bounds affect weighting and which mediator values must be observed in each stratum.

## Build

```bash
quarto render        # build the book
quarto preview       # live preview
```

Render both formats together. The full render refreshes `_freeze/` and builds the HTML and PDF editions in `_book/`, including a copy of `lean/`. Commit the rendered files with the sources. On push to `master`, `.github/workflows/publish.yml` deploys the committed `_book/` to GitHub Pages.

## Requirements

R and Quarto. The authoritative dependency list is the book's own appendix,
*R Packages Used in This Book* (`package-ecosystem.qmd`). It is derived from the
`library()` calls in the chapters, separates CRAN from Bioconductor and
GitHub-only sources, and marks the packages needed only for non-executed
examples. Keeping a second list here just lets the two drift apart, which is what
had happened: the list this replaces named 23 packages where the chapters load
more than 60, and put `synthdid` among the CRAN installs when it is GitHub-only.

One thing worth doing before a first build, since it is easy to miss: `pcalg`
needs Bioconductor dependencies, installed once.

```r
install.packages("BiocManager")
BiocManager::install(c("graph", "RBGL", "Rgraphviz"))
install.packages("pcalg")
```

Package versions are not pinned; an `renv.lock` would be the durable fix.

`execute: freeze: auto` means an ordinary render reuses stored results from
`_freeze/` and only re-executes changed chapters. For a genuine cold build,
`rm -rf _freeze && quarto render`. Render all formats in one command --- a
format-specific render such as `quarto render --to html` clears `_book/` and
takes the PDF with it.

> **2026-06-07:** Math/code review pass — see `CLAUDE.md` (Review pass section) for the list of corrections. Audit trail in `../_review/`.
>
> **2026-06-12:** Second review pass (derivation-focused, all 20 chapters; audit trail in `../_review2/`, fixes in `../_review2/FIXLOG.md`). Highlights: repaired policy-tree example (3-action score-matrix bug), panel causal-forest DGP (no actual FE confounding + wrong stated truth), interventional-effects decomposition now matches the `medoutcon` estimand, stabilized-weight display, PC α-tradeoff direction, True-MAG endpoint encoding (arrows were reversed), and the non-identifiability `causaleffect` example (was identifiable as coded).

> **2026-06-13:** Technical-audit fix pass (Codex audit in `../_technical_audit_20260613/`). Fixed sharp-RD DGP sign (jump now on the treated side; estimate ≈ +2, verified); rewrote the brittle RMST KM-integration helper; strengthened mediation natural-effect assumptions and labeled CDE IPW as discrete-mediator-only; defined the panel causal-forest within estimand precisely; added AIPW SE/cross-fitting caveats; corrected "doubly robust" phrasing and the nonparametric plug-in critique; qualified continuous-treatment DR; separated IV conditional-independence from exclusion; renamed trimmed/untrimmed IPW weight columns; hardened the BCF subprocess fallback; clarified the CPDAG-F1 orientation-only metric, the simplified latent-MAG oracle, and the PISA design approximation; removed `mean()` around scalars. Fixed pre-existing version drift exposed on re-render (rdrobust 4.0.0 dropped `all=`; fixest IV no longer allows the running variable in both endogenous and instrument lists). Corrected the `renv`-pinned claim in the preface. Rendered clean.

> **2026-07-30:** Review of the 2026-07-28 `poisson-iv` rewrite (report in `../_review3/review_20260730.md`). The mathematics checked out — Terza's exact correction, the first-order Taylor expansion behind Approach B, the logit generalized-residual collapse, and the claimed probability limits were all re-derived or re-verified at n=10^6. Four corrections: all six citations to Imbens & Wooldridge were re-pointed from the 2009 *JEL* paper to their actual source, the 2007 NBER Summer Institute Lecture Notes 6 on control functions (new bib entry); a truncated quote was restored to include "and still adopt (3.25)", which had reversed its meaning; rho is now defined as the coefficient in E(exp(c1)|v2) = exp(rho*v2) rather than as a correlation (the chapter's own DGP has correlation 1 while rho = 0.2); and two leftover passages recommending Approach A were reconciled with the takeaway's recommendation of B. Approach C is now presented as a bias-variance tradeoff rather than a ranking: Mullahy's moments are consistent here (0.8015 at n=10^6), but at the chapter's n=5000 C is roughly three times as noisy as B and so has the worst RMSE of the three.

> **2026-08-15:** Simulation write-up pass across all 20 content chapters. Every chunk now has prose before it saying what it does and — for simulated data — the complete DGP (sample size, every distribution, the treatment and outcome equations, the true parameter), and prose after it saying what the output shows. Real-data chapters describe the sample in place of a DGP. No DGP, estimator or result was changed, apart from two fixes: the BCF subprocess in `bayesian-causal` set no seed (so its posterior moved on every real execution, hidden by the knitr cache — a seed in the parent session does not reach a separate R process, so `set.seed(42)` now sits inside the `Rscript` call), and the `adjustmentSets` calls on non-identified graphs in `graphs-identification-estimation` and `graph-to-estimate` printed literally nothing, which is indistinguishable from a failed chunk; they now report the count. Where a chapter printed estimates with no benchmark, the truth was derived analytically from the DGP and added: the Weibull survival risk difference ($-0.108$) and RMST difference (0.271), the mediation $CDE(0) = 0.222$ / $NDE = 0.218$ / $NIE = -0.008$, the LMTP policy means (0.125 and 1.125, contrast exactly 1), the staggered-DiD true ATT (3.677, against ETWFE's 3.67), and the shift-share DGP itself, which existed only inside the stored CSVs. Six prose/output mismatches were corrected — most notably that the continuous-treatment chapter's "naive regression ignores confounding" is false for its own DGP (the bias is exactly zero by cancellation), that the shift-share claim "the industry IVs are all near the true effect" contradicts a range of $-39.5$ to $2.6$ (harmless, and the algebra shows why), and that the IV/RDD chapter's "these two results are very different" does not survive `rdrobust`'s standard error of 0.179. Full itemisation in `CLAUDE.md`.

> **2026-08-12:** Prose tightening pass across 4 foundational chapters (`identification`, `estimation`, `did`, `iv-rdd`) — compressed wordy openings, switched to "we" voice, tightened explanations. Mirrored in the Julia companion. No code or results changes.

> **2026-07-30 (deep read):** Full-depth pass over every topic, reviewed **paired**
> against the companion book so each acts as the other's control (log:
> `../_review3/deepread_causal_books.md`). The pairing is what found most of the
> errors; the recurring defect is a correction that landed in one book, chapter, or
> section and not its twin.
>
> Corrections here: the synthetic-DiD summary printed an unexplained `NA` standard
> error (the jackknife is undefined with a single treated unit — California — so a
> placebo SE was added, and the resulting interval includes zero); the
> continuous-treatment dose-response `1 + 2d - 0.15d^2` was described as
> "hump-shaped ... falls at high doses" when its vertex at 6.67 lies beyond the
> largest dose observed; the policy-tree prose claimed a single threshold near 0.5
> where the printed depth-2 tree yields a non-monotone rule; "True_Psi" in
> `nonparametric` was a realized-sample mean whose own sampling SD (0.020) rivals
> the estimator SEs, replaced by the exact population ATE 0.202785; the front-door
> estimate in `graphs-identification-estimation` had no truth to check it against
> (derived analytically: 0.0547); and the section titled "Comparing matching to
> weighting" contained no comparison — the two estimates are exactly one standard
> error apart, with *p* flipping 0.005 to 0.098 while the *better*-balanced method
> gives the smaller estimate.

> **2026-08-24:** Handwritten-markup pass. Read the ink from a stylus-annotated copy
> of the rendered PDF (31 of 300 pages carried marks; located by pixel-diffing the
> annotated file against the pristine `_book/` build, since tablet exports flatten
> strokes into the page content stream and leave no annotation objects to read).
>
> Three PDF layout complaints turned out to have causes elsewhere than the text.
> Both "too much space" marks came from a single source: `scrbook` sets
> `\flushbottom`, so any page whose content falls short stretches the flexible glue
> around headings and lists into visible mid-page gaps — `\raggedbottom` in
> `latex-compat.tex` fixes the whole book. The mermaid flowchart printed at native
> size and ran off the page across two spreads; it needs `%%| fig-width` *and*
> `diagramPadding`, because fig-width alone still clips the widest node. And the
> six benchmark labels in the sensemakr contour plot overprinted into an unreadable
> blob, fixed by cutting the axes to the region the benchmarks actually occupy.
> Also split the Manski bounds equation, which overflowed the margin, and removed a
> `\boxed{}`.
>
> On content: a section was deleted at the author's instruction, along with seven
> struck sentences; four passages marked unclear were rewritten, including the
> shift-share chapter opening, which never said which regressor was endogenous.
> New material answers four marginal questions. The matching chapter gains a
> section relating matching and weighting to regression adjustment, IPW and AIPW —
> anchored on two verified facts, that hand-built odds weights equal `weightit`'s
> propensity-score weights to machine precision, and that entropy balancing's
> weighted difference in means equals its regression-adjusted fit to nine decimals
> because exact mean balance leaves a linear outcome model nothing to correct.
> `nonparametric` gains a derivation of the plug-in estimator's first-order
> nuisance bias and the AIPW drift term, replacing a claim that had rested on a
> simulation. `continuous-treatments` gains the theory behind all three of its
> estimators. Chapter 15's prose was trimmed by 14% with every code chunk left
> byte-identical.

> **2026-08-29:** Absorbed the theory from the blog book's FE-Poisson chapter into
> `poisson-iv.qmd`, which it had come to duplicate. Three additions. A section on
> why FE Poisson has no incidental-parameters problem, and the software that
> follows (`ppmlhdfe` over `xtpoisson, fe`; `ivpoisson` cannot absorb HDFE, which
> is why the chapter uses a control function at all). Lin & Wooldridge's result
> that the FE residual and the Mundlak residual give numerically identical
> estimates, framed as a reparameterization — the two differ by a unit constant
> and the second stage already carries a free unit effect — and verified
> numerically at 3e-15. And a correction: the practical-workflow section had said
> that an insignificant coefficient on the control function "supports" plain
> fixed-effects Poisson, which is exactly the pretest Guggenberger (2010) shows
> has asymptotic size one. That step now describes the test without licensing the
> model switch, and a new subsection gives the mechanism, stated as an analogy
> since Guggenberger's results are for linear models.

> **2026-12-03:** Corrected the population target for partialling-out in Chapter 8, the Proposition 99 estimator comparisons in Chapter 12, probit tail calculations in Chapter 17, and the event-risk contrast in Chapter 19.

## December 2026 proof review

Chapter 14 separates the population PLIV benchmark from the fitted fixed-depth forest. Chapter 23 gives a sufficient score check for the bootstrap fits and states what remains conditional on solver accuracy. See the local [proof reader](lean/CausalEconometrics.html) for assumptions and numerical checks.
