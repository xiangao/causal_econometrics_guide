# Causal Econometrics with R in Lean

Suppose we want to check a calculation in the R book. Click on the chapter number below for the Lean proof, the assumptions and what we got when we ran the R code again. To read the chapter itself click on the link in the **HTML book** column.

For instance, how often does the treatment effect interval cover the true effect? In [Chapter 8](#chapter-8.-nonparametric-estimation) we give the assumptions and count how often we cover in 100 simulations. In [Chapter 19](#chapter-19.-causal-survival-analysis) two people have the same recorded time after rounding. For one we observe the event and for the other we observe censoring. This happens only once through year five in the CSV. Does it matter which weight we use for the event? We show why we have to use the censoring weight just before the jump. We made this correction in the book code.

## Source inventory

The R edition incorporates 14 corrections across Chapters 13, 17–20, 22 and 23. The linked patches record the changes relative to `9068c14`. The replication reports retain the original calculations for comparison. In particular, the corrected [first-entry analysis](#which-covariance-belongs-to-first-entry) uses the covariance of the event-time averages.

Lean checked the dependencies of 1,085 public theorems in the 111 main modules and 3,452 in the 698 companion modules. The only axioms used were propositional extensionality, classical choice and quotient soundness. The chapter order and counts of all 161 labeled equation displays match the 23 chapters and package appendix in the local R checkout based on `aaff662`. The list excludes the preface and bibliography. We checked the revised [Chapter 14](#when-does-inverse-weighting-recover-late) and [Chapter 23](#does-the-default-logit-fit-meet-the-score-condition) passages against their assumptions separately. Each chapter records the scope of its proofs and any outstanding claims. Run `lake build` in the project root and in `oracle-clt/` to check both builds. Run `./render-reader.sh` in the root to rebuild the browser reader.

The [proof audit](output/book-audit.md) also checks two theorems in the standalone [PAG executable](code/pag.lean). The [theorem inventory](output/proof-inventory.csv) gives the source file, line and axiom dependencies for each of the 4,539 results. The [manuscript inventory](output/chapter-inventory.csv) lists each equation label. One proof can use several displays, and some displays state definitions or assumptions. To repeat the checks, also run `lake build pag` in the project root and render [the audit](report/book-audit.Rmd) to `output/`.

Say we know the whole distribution of the variables we observe. Can we still get two different answers for the effect of an intervention? In Chapter 3 we prove soundness and completeness of recursive ID for the finite models below. If we get a hedge from ID we can construct two models with just four states per vertex. We get the same strictly positive distribution for the observed variables. Pick any treatment assignment and we get different distributions of the outcome. Suppose we calculate an AIPW interval using the fitted regressions in Chapters 4 and 6. How often should it cover in a large sample? We work this out for numerically fitted regressions under correct specification on a fixed finite set of profiles. What if we get just one working model right? In Chapter 6 we give results for the AIPW and IPWRA intervals with either model correct. We allow exact fits and fits we can check numerically. Chapter 5 proves sharpness over calibrated weights and consistency of the fitted sensitivity bounds for finite profiles. It proves bootstrap coverage bounds for 1,000 resamples with saturated or shared regression coefficients under the finite-support conditions below. When we use entropy balancing for the LaLonde data do we get a solution? Can we get two? We prove existence and uniqueness in Chapter 7. We can use the same point estimate for two different purposes. We might want the ATT in a fixed population or we might want to average over the covariates of the people treated in our sample. We derive the sandwich variance each way. We allow for numerical error in all three fits. We also check what happens to the stacked sandwich when we use finite differences. In Chapter 8 we estimate the ATT and ATE on the same people using cross-fitting. How do we get a confidence interval for the difference? We use the joint limit and prove coverage under overlap and conditions on the prediction rates. For each fixed contrast we attain the [variance lower bound under local alternatives](#efficiency-under-local-alternatives). We derive the normal limit and the variance estimate for each of the two DoubleML estimators. Do the fixed treatment forests we used in the examples meet the required prediction rates? They can’t, even with [propensity clipping](#doubleml-interactive-regression). Chapter 9 derives [HC3 inference for the best linear projection](#best-linear-projection-and-hc3-inference) under two conditions on the fitted scores. We give [sufficient stability conditions](#when-stability-gives-valid-projection-intervals) and check how first-stage fits affect out-of-bag predictions. We also derive [intervals for sorted groups](#gates-with-estimated-rankings) and the contribution of estimated cutoffs to their variance. We prove [coverage for independently evaluated policies and rankings](#independent-evaluation-of-policies-and-rankings) and derive the [panel slope after demeaning](#what-does-the-panel-forest-estimate). Chapter 10 gives [an exact paired dose interval](#a-paired-dose-interval-with-unknown-variance) with estimated error variance. We derive [the policy contrast variance](#two-period-policy-inference) and check which approximation fails under a fixed weight cap. Chapter 11 proves that [a full BART sweep](#the-full-bart-sweep) preserves the joint posterior of the forest and noise variance. We give [an exact BCF counterexample](#when-does-shrinkage-change-the-bcf-effect) and check the [prognostic scale update](#checking-the-bcf-scale-update). Chapter 12 derives [the fitted linear ETWFE comparisons](#which-comparisons-does-linear-etwfe-fit) and explains the [county estimates](#what-changed-in-the-county-estimates). We show [when the Poisson fit allows unit intercepts](#can-we-average-over-unit-intercepts) and [what taking logs changes](#taking-logs-of-counts). We derive [the spatial comparison](#which-units-enter-equation-12) and explain [why the Brazil estimates differ](#why-the-brazil-estimates-differ). We show [why a lead can reflect later effects](#can-a-lead-reflect-effects-after-adoption) and [when totals identify persistence](#which-persistence-parameter-does-the-path-identify). We derive [quasi-likelihood consistency](#when-does-the-working-likelihood-recover-the-common-parameters) and show [why Gaussian shrinkage can miss the oracle risk](#does-gaussian-shrinkage-attain-the-oracle-risk). We prove [sandwich interval coverage](#which-standard-errors-survive-a-change-in-the-impact-distribution) and derive [the effect of the fourth moment](#why-does-only-one-variance-change-here). We derive [the three synthetic comparison regressions](#which-regressions-give-did-synthetic-control-and-synthetic-did) and check [the California placebo calculation](#what-can-one-treated-state-tell-us). Chapter 13 shows [what continuous doses identify](#what-does-the-observed-law-identify-at-a-continuous-dose), constructs [smooth examples with different causal slopes](#which-slope-can-differ-even-under-strong-trends) and proves [consistency of a shrinking interval estimator](#how-many-observations-enter-a-shrinking-interval). We derive [the rank condition for cohort slopes](#which-cohort-slopes-can-we-estimate) and [the effect of adding cohort trends](#how-much-of-the-slope-change-comes-from-fitted-trends). We prove [when the two pretrend regressions agree](#when-do-the-two-pretrend-regressions-agree) and show [how post-entry outcomes can produce a lead](#can-a-post-entry-effect-produce-a-lead). We correct [the first-entry covariance](#which-covariance-belongs-to-first-entry) in the replication and derive [coverage for the continuous sensitivity test](#what-coverage-does-the-continuous-test-guarantee). In Chapter 14 we work out the [Wald ratio](#what-does-random-assignment-identify) and the [sharp ATE interval](#how-wide-is-the-ate-interval). Say everybody takes the treatment we assign. Can we tell how many of them are worse off with treatment? Even here the [share harmed](#can-we-tell-who-loses) can remain unknown. We derive [the control-function variance ratio](#why-do-the-standard-errors-differ) and the [exact residual test](#when-is-the-residual-test-exact). We prove [when covariate adjustment preserves a complier interpretation](#when-do-covariates-preserve-a-complier-interpretation), bound [the slope under zero effects](#how-large-can-the-error-be-under-zero-effects) and check [fitted propensity weighting](#when-does-inverse-weighting-recover-late). We recover [cutoff limits from observed averages](#what-does-the-observed-law-tell-us-at-the-cutoff), derive the [corrected local weights](#which-scores-enter-the-corrected-interval), bound [interval coverage](#how-does-the-correction-change-precision) and explain [why the corrected first stage changes sign](#what-happens-when-the-first-stage-changes-sign). We compute [exact permutation probabilities](#what-does-a-zero-permutation-count-mean) and bound [sensitivity to unequal assignment odds](#how-sensitive-are-the-adjacent-quarter-tests-to-selection). Chapter 15 derives the [weighted shock regression](#which-regression-belongs-at-the-shock-level), separates [two identification arguments](#which-assumptions-identify-the-slope) and gives [exact shock tests](#what-can-twenty-shocks-tell-us). We show [how concentrated exposure affects precision](#why-does-one-industry-change-precision-so-much). Chapter 16 derives the [strongest recentered first stage](#when-does-recentering-identify-the-slope), explains [why the eligibility estimates differ](#why-do-the-eligibility-estimates-differ) and computes the [score variance under the policy design](#how-much-do-the-policy-draws-change-the-slope). We invert the [trade reshuffle tests](#can-a-grid-miss-part-of-the-confidence-set) on the real line and derive a [spillover test](#can-we-test-the-spillover-alone) that conditions on selected school assignments. Chapter 17 derives the [conditional exponential moment](#which-mean-restriction-justifies-the-control-function), shows [when unit means reproduce the within fit](#why-do-unit-means-reproduce-the-within-fit) and checks the [profiled Poisson regression](#what-identifies-the-profiled-poisson-slope). We also check [when the Terza correction is exact](#when-is-the-terza-correction-exact) and [search the whole profile](#how-do-we-check-the-whole-profile). For [multiplicative GMM](#what-does-the-multiplicative-iv-moment-require) we show [which instrument dates are valid](#which-instrument-dates-are-valid) and [what happens when rank fails](#what-if-rank-fails). Chapter 18 derives the [longitudinal g-formula](#how-does-sequential-exchangeability-identify-the-g-formula) and explains [why the two regression sums differ](#why-do-the-two-regression-sums-differ). It also shows [why capping raises the unrestricted contrast](#why-does-the-cap-raise-the-contrast) in the simulation. For longitudinal TMLE we derive [the efficiency bound](#what-is-the-efficiency-bound-in-this-simulation) and check [the default probability floor](#does-the-default-probability-floor-matter). Chapter 19 proves [uniform convergence of weighted Kaplan–Meier](#when-does-weighted-kaplanmeier-converge), checks [survival at the administrative cutoff](#what-happens-at-the-administrative-cutoff) and derives [the direction of the change under a cap](#which-gain-does-the-cap-estimate). We also derive [Cox partial likelihood](#who-fails-next-in-the-cox-model), prove [coefficient consistency](#when-do-the-fitted-cox-coefficients-converge) and check [interval coverage](#how-well-did-the-cox-interval-cover). For unrounded observations we prove [asymptotic coverage from the observed failure law](#when-does-the-cox-interval-cover). Chapter 20 derives [controlled effects](#identifying-a-controlled-direct-effect), [consistency with fitted regressions](#when-does-augmentation-correct-a-wrong-model) and [natural effects](#what-identifies-the-natural-effects). For [interventional effects](#what-changes-when-treatment-affects-a-confounder) we derive [the influence value](#how-does-one-observation-affect-the-estimate) and check [the targeting step](#can-row-order-change-the-targeting-step). Chapter 21 proves [completeness of the three orientation rules](#does-pc-find-every-forced-arrow) on all realizable finite skeletons. We derive [oracle PC-stable recovery](#which-tests-can-affect-recovery) and bound graph error using the comparisons eligible under the oracle. We prove [two-phase GES recovery](#when-does-ges-recover-the-true-class) and [consistency of Gaussian BIC](#how-accurate-must-the-covariance-be) under a covariance error bound. Chapter 22 proves [preservation of observed separations](#what-survives-when-we-hide-variables) and [FCI skeleton recovery](#why-does-possible-d-sep-suffice). We check [which errors survive exact tests](#which-errors-survive-exact-tests), prove [orientation rule soundness](#what-do-the-orientation-rules-establish) in the no-selection model and [enumerate the full class](#which-circles-have-witnesses). Chapter 23 derives [front-door interval coverage](#what-do-500-resamples-cover) with continuous outcomes and 500 resamples. We derive the same limit for the [refitted backdoor estimate](#what-changes-when-both-regressions-are-refitted) under conditions on the design and fitting equations.

I follow the Quarto order in the R book. In the last column I counted the labeled display equations in each file. The notes for the chapter say just what we checked in Lean and in R.

| Lean proof notes | HTML book | Labeled displays |
|---|---|---:|
| [Chapter 1. Identification](#chapter-1.-identification) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/identification.html) | 13 |
| [Chapter 2. Causal estimands](#chapter-2.-causal-estimands) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/causal-estimands.html) | 5 |
| [Chapter 3. Graphs, identification and estimation](#chapter-3.-graphs-identification-and-estimation) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/graphs-identification-estimation.html) | 3 |
| [Chapter 4. Applied graph workflow for smoking cessation](#chapter-4.-applied-graph-workflow-for-smoking-cessation) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/smoking-cessation-graphs.html) | 1 |
| [Chapter 5. Sensitivity analysis](#chapter-5.-sensitivity-analysis) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/sensitivity-analysis.html) | 4 |
| [Chapter 6. Estimation](#chapter-6.-estimation) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/estimation.html) | 12 |
| [Chapter 7. Matching](#chapter-7.-matching) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/matching.html) | 1 |
| [Chapter 8. Nonparametric estimation](#chapter-8.-nonparametric-estimation) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/nonparametric.html) | 9 |
| [Chapter 9. Heterogeneous effects](#chapter-9.-heterogeneous-effects) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/heterogeneous-effects.html) | 5 |
| [Chapter 10. Continuous treatments](#chapter-10.-continuous-treatments) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/continuous-treatments.html) | 7 |
| [Chapter 11. Bayesian causal inference](#chapter-11.-bayesian-causal-inference) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/bayesian-causal.html) | 1 |
| [Chapter 12. Difference-in-differences](#chapter-12.-difference-in-differences) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/did.html) | 18 |
| [Chapter 13. Continuous-dose difference-in-differences](#chapter-13.-continuous-dose-difference-in-differences) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/did-continuous.html) | 13 |
| [Chapter 14. Instrumental variables and regression discontinuity](#chapter-14.-instrumental-variables-and-regression-discontinuity) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/iv-rdd.html) | 11 |
| [Chapter 15. Shift-share IV](#chapter-15.-shift-share-iv) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/shift-share-iv.html) | 8 |
| [Chapter 16. Recentered instruments](#chapter-16.-recentered-instruments) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/recentered-instruments.html) | 8 |
| [Chapter 17. Poisson IV](#chapter-17.-poisson-iv) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/poisson-iv.html) | 15 |
| [Chapter 18. Longitudinal g-methods](#chapter-18.-longitudinal-g-methods) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/g-methods.html) | 2 |
| [Chapter 19. Causal survival analysis](#chapter-19.-causal-survival-analysis) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/survival-causal.html) | 4 |
| [Chapter 20. Mediation](#chapter-20.-mediation) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/mediation.html) | 16 |
| [Chapter 21. Causal discovery](#chapter-21.-causal-discovery) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/causal-discovery.html) | 5 |
| [Chapter 22. Causal discovery with latent variables](#chapter-22.-causal-discovery-with-latent-variables) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/causal-discovery-latent.html) | 0 |
| [Chapter 23. From graph to estimate](#chapter-23.-from-graph-to-estimate) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/graph-to-estimate.html) | 0 |
| [Appendix. R packages used in the book](#appendix.-r-packages-used-in-the-book) | [Read chapter](https://xiangao.github.io/causal_econometrics_guide/package-ecosystem.html) | 0 |

## Chapter 1. Identification

[Lean source](CausalEconometricsLean/Identification.lean). In equations 1–4 we define the two group effects. Given the totals and positive shares of both groups, ateMixture checks how to average them. In equations 7–10 suppose the untreated means agree within each participant profile. By consistency we observe the untreated outcome for the controls. Weight their means by the participants’ profile frequencies. In attStandardization we get the mean participants would have had without treatment, for finitely many profiles. We need a positive fraction participating to interpret the ATT.

For equation 4, `populationEffectMixture` proves the mixture directly for an integrable individual gain on any probability space. With positive shares in both arms, the population average gain equals the participant average times the participant share plus the nonparticipant average times the remaining share. Gains may have a continuous distribution and participation may depend on them. The identity therefore holds even when the two groups have different average gains.

For equations 7–9, `transportedControlMean` allows continuous covariates. We average the control regression over the distribution of age and income among participants. The proof assumes this regression gives participants’ conditional mean untreated outcome and that any set of profiles with zero probability among controls also has zero probability among participants. Under that overlap condition, changing the regression on a set unseen in the control population cannot change the standardized mean. This is a population result about the true regression.

We get \$35,000 for the mean assets of the participants had they stayed out. We observe \$38,000. Subtracting we get an ATT estimate of \$3,000. We do both calculations exactly in Lean.

Theorem `randomAssignmentArmMeans` verifies the population argument preceding equation 11. Suppose assignment is independent of the untreated potential outcome, its mean exists, and both groups have positive probability. The mean untreated potential outcome among participants then equals the mean among nonparticipants. By consistency, we observe that latter mean in the control group. This explains why its population counterpart identifies the missing mean even with continuous outcomes.

For equation 11, `randomizedArmMean` verifies the random-assignment argument. Hold the potential outcomes of $N$ people fixed and assign exactly $k>0$ people to an arm, with each person equally likely to enter it. Averaged over assignments, each person contributes their potential outcome times $(k/N)/k=1/N$ to the arm mean. Applying this to both nonempty arms shows that the expected difference in means equals the finite-population ATE. Applying it to the individual effects also shows that the expected effect among the assigned participants equals that ATE. A particular assignment can give a different realized participant effect. Theorem `completeRandomizationInclusion` derives the inclusion probability directly for uniform assignment among all groups of the specified size. To count groups containing one particular person, set that person aside and choose the remaining group members from everyone else. Dividing by the total number of possible groups gives $k/N$.

Equation 11 also applies when each person is independently assigned treatment with the same probability $0<p<1$. The number treated is then random. Theorem `bernoulliGivenCount` proves that conditional on observing $k$ treated people, every group of that size is equally likely. Each assignment has the same probability $p^k(1-p)^{N-k}$. When $0<k<N$, the fixed-size argument above gives an unbiased difference in means conditional on that count. At either extreme one sample mean is undefined.

For continuous covariates, `transportedPopulationATE` verifies the two-arm argument following equation 13. At each profile, subtract the observed control mean from the observed treated mean. Average that contrast using the target population’s distribution of profiles. The result equals the mean individual gain when both potential outcomes are integrable, both arm regressions give the corresponding target conditional means, and each arm covers the target population's profiles up to sets of probability zero.

For the quantile discussion after equation 13, `transportedOutcomeCDF` applies standardization to the event that an outcome is at or below a threshold. Under overlap and conditional exchangeability for each such event, averaging the arm-specific conditional probabilities over the target profiles recovers the entire marginal distribution function. We can then take the same quantile in each recovered distribution and subtract. This argument requires no assumption about how a person's two potential outcomes are paired.

For the ATE in equations 12–13 use the population share of each profile. We need both arms in every profile of positive probability. In ateStandardization we verify this weighted average of mean differences for finitely many profiles under conditional mean exchangeability.

[Population weighting proof](CausalEconometricsLean/PopulationWeighting.lean). Say we want to know what fraction would have assets of at most \$35,000 if everybody participated. We can do this for any cutoff we like and for either arm. In armCDF we assume consistency, conditional independence of assignment and the potential outcome in that arm given the covariates, positive conditional probability of the arm and integrability of the weighted indicator. This gives us each marginal distribution. Now pick a probability strictly between zero and one. How low can we make the cutoff and still reach this probability? We take the infimum in each distribution. In marginalQTE we subtract the control quantile from the treatment quantile to get the marginal quantile treatment effect. We haven’t had to say how the two potential outcomes for the same person go together.

In the book we standardize. Given the covariates divide the probability of being in the arm and at or below the cutoff by the probability of being in the arm. We average over the target population in standardizedCDF and take the quantile difference in standardizedQTE. The two assignment probabilities can come arbitrarily close to zero. We need them positive almost surely but no separate integrability assumption on the inverse weights.

## Chapter 2. Causal estimands

[Lean source](CausalEconometricsLean/Estimands.lean). For the individual gain 1 + 2X, groupMeanEffect gives the average gain under any probability distribution with integrable X. A group with mean X of one half has average gain 2. In the second assignment design, complierWindow gives the width of the compliance interval as the smaller of one half and one minus the baseline propensity. The reflectedOutcomes identity supplies the algebra for the two symmetry centers in the median discussion. The theorem exampleMedians now proves the median inequalities for 0.25 under control and 2.25 under treatment under independent reflection-symmetric covariate and noise laws. Their difference is 2. The theorem uniqueMedian proves uniqueness whenever every nonempty open outcome interval has positive probability. Two distinct medians would place at least half the population on either side of a positive-probability gap, exceeding total probability one. The theorem gaussianOutcomeSupport verifies that independent Gaussian noise with positive variance gives positive probability to every open outcome interval. The theorem gaussianExampleMedians applies this to the chapter’s two independent standard normal draws and any independent covariate symmetric about one half. For intercept and slope equal to 0 and 0.5 under control, and 1 and 2.5 under treatment, the unique medians are 0.25 and 2.25. Their population difference is exactly 2. The reported 2.009 is the sample estimate. Theorem `reflectedOutcomeCDF` extends the reflection argument to arbitrary cutoffs. Under each continuous, strictly increasing outcome distribution in this example, the quantiles at $q$ and $1-q$ sum to twice the symmetry center. The two complementary QTEs therefore sum to four. Integrating the conditional normal CDF over the uniform covariate and inverting it gives population QTEs of 1.71258 and 2.28742 at the 10th and 90th percentiles.

Theorem `selectionMeanOrder` gives the direction of the selection effect. If the probability of entering a group rises with X, weighting by that probability raises the mean of X or leaves it unchanged. A decreasing probability gives the reverse ordering. Theorem `selectiveDesignWeights` verifies these selection patterns for the second design’s clipped assignment probabilities. At fixed U, treatment uptake is nondecreasing in X, while the complier window narrows or stays constant. Independence of U and X preserves these orderings when averaging over U. Since the individual gain rises with X, the population effects satisfy LATE ≤ ATE ≤ ATT. Integrating the design probabilities gives 1.9233, 2, and 2.1246 respectively (book commit `6c5835a`).

For the chapter’s uniform covariate X, `uniformGainQuantile` proves that the population quantile of the individual gain at probability q is 1 + 2q for 0 < q ≤ 1. The 10th and 90th percentiles are 1.2 and 2.8. The chapter’s paired simulated outcomes give 1.194 and 2.800, while differencing the two marginal outcome quantiles gives 1.709 and 2.283. Book commit `bc5605f` reports both calculations.

Theorem `reflectedGainCoupling` verifies two different ways to pair the chapter’s potential outcomes. Reversing the sign of the treated outcome noise preserves its conditional distribution at each covariate value and every marginal QTE. The original gain is positive for everyone. In the alternative the gain equals $1+2X-2S$, and integration over the chapter’s uniform covariate and Gaussian noise gives a 17.81% probability of harm. Even knowing both arm distributions at each $X$ leaves this probability undetermined.

Theorem `harmThresholdBound` gives an upper bound that holds for every pairing with those conditional arm distributions. Choose the midpoint between the two conditional outcome means at each $X$. If someone is harmed, their treated outcome is below that midpoint or their control outcome is above it. Each tail has conditional probability $\Phi(-(1+2X)/(2\sqrt{1.09}))$. Integrating their sum over $X$ gives an upper bound of 35.62%. The 17.81% from reversing the noise is one attainable harm rate; it does not exhaust what the marginal distributions allow us to bound.

Theorem `gaussianHarmUpper` connects the midpoint argument directly to the two Gaussian arm distributions. At a given profile, let the treatment raise the mean by $g$ and let both outcomes have standard deviation $s>0$. Under every joint distribution with those marginals, the fraction harmed is at most $2\Phi(-g/(2s))$. The dependence between the two outcomes is unrestricted.

To approach the harm bound, assign the treated outcome its uniform rank $u$ and assign the control outcome rank $u+d$ modulo one within each covariate profile. Theorem `uniformRankRotation` verifies preservation of uniform averages. Theorem `uniformRankRotationLaw` proves that rotating by any amount between zero and one preserves the entire uniform probability law on the half-open unit interval, including at the wrap point. Theorem `rotatedRankHarm` shows that subjects on the nonwrapping segment are harmed whenever the control CDF at the treated outcome is below $u+d$. For the two shifted normal distributions choose $d$ just above the maximum difference between their CDFs. Theorem `gaussianGapMidpoint` proves that the CDF difference has its unique maximum at the midpoint of the two means, given its derivative as the difference of the two equal-variance Gaussian densities. The derivative is positive below that midpoint and negative above it. Theorem `gaussianCDFDerivative` derives the required derivative directly for the CDF of mathlib’s Gaussian probability measure with positive variance. Theorems `gaussianCDFLocation` and `gaussianArmCDFOrder` establish the ordering required by the rotation: raising the mean by a positive amount shifts the cutoff down by that amount in the original CDF, so the treated CDF is strictly smaller at every finite cutoff. Theorem `gaussianCDFGapStrict` then proves the strict midpoint maximum for those Gaussian distributions, for any two ordered means and any common positive variance. Thus equality at the maximum affects only one outcome value per covariate profile, which has probability zero under the continuous treated outcome law. Using 1,000 equally spaced midpoint ranks at each of 1,000 covariate midpoints, R found 35.5691% harmed, within 0.05 percentage points of the continuous upper bound. This finite calculation uses a permutation within every covariate profile. Theorem `rotatedRankHarmExact` gives the corresponding exact probability at a fixed profile. Suppose the control CDF dominates the treated CDF and their maximum gap $d$ is attained only at an outcome with zero probability. With uniform ranks and the usual continuous inverse-CDF identities, rotating by $d$ harms precisely the ranks below $1-d$, apart from null events. Wrapped ranks cannot be harmed because their rotated rank is at or below the original rank. The resulting conditional harm probability is $1-d$. Theorem `measurableGaussianPairHarm` verifies measurability of the joint harm event for the chapter’s two linear outcome means and profile-dependent rotation, given measurable noise CDF and quantile functions. The wrap threshold may vary with $X$. Theorem `gaussianQuantileOrder` derives the inverse-CDF comparison for every Gaussian distribution with positive variance and every interior rank. The CDF is continuous, its derivative is strictly positive, and its limits at the two tails are zero and one. Thus each rank corresponds to exactly one outcome, and an outcome falls below that quantile exactly when its rank falls below the target. Theorem `gaussianQuantileMeasurable` supplies a single measurable Gaussian quantile function satisfying these identities simultaneously at all interior ranks. Its values outside the open unit interval can be assigned without affecting uniform-rank probabilities. Theorem `gaussianQuantileLaw` shows that evaluating this function at a uniform random rank gives exactly the specified Gaussian measure. It proves equality of the entire outcome laws by matching their CDFs at every real threshold. Theorem `rotatedGaussianArmLaw` applies both results to Lebesgue-uniform ranks on $[0,1)$. It constructs one quantile function for the arm and proves that every rotation, including zero rotation, yields that same Gaussian law. Theorem `populationHarmFromProfiles` integrates that equality over the covariate distribution when the joint harm event is measurable and the rank draw is independent of the covariate. Theorem `gaussianMidpointHarmTail` derives the integrand from the two arm CDFs: the complement of their midpoint gap is twice the centered Gaussian lower-tail probability at half the negative mean difference. Theorem `gaussianHarmPair` combines the distribution and harm results in a single existence statement at each fixed covariate profile. For any two ordered Gaussian means and a common positive variance it constructs both outcomes on the same uniform rank space, proves both marginal laws, and attains the midpoint harm bound exactly. For the Gaussian design, the resulting integral of $2\Phi(-(1+2x)/(2\sqrt{1.09}))$ from zero to one evaluates to 0.3561829032. Direct quadrature and the normal-CDF antiderivative $z\Phi(z)+\phi(z)$ agree to within $10^{-12}$.

Theorem `chapterTwoPopulationHarm` establishes population attainment in one statement. It constructs jointly measurable treated and control outcomes from a uniform covariate and an independent uniform rank. For every covariate value in the design, their conditional distributions are the two prescribed Gaussians. Their population probability of strict harm equals the two-tail integral above. Theorem `commonGaussianHarmPair` uses the same centered noise quantile at every covariate value; only the mean shifts and rank rotation vary. At the chapter’s noise variance 1.09, the sharp upper bound is therefore approximately **35.62%**. Lean proves equality to the integral; R evaluates the decimal.
Theorem `chapterTwoPopulationHarmUpper` verifies the other half of the population result. For any measurable pairing generated from a profile and an independent latent draw, the population fraction harmed is bounded by the average of the profile bounds whenever the specified conditional Gaussian laws hold almost everywhere. With the chapter’s uniform profile distribution, this upper bound is exactly the integral attained by `chapterTwoPopulationHarm`.

We can check the numerical integration with two endpoint evaluations. Write $F$ and $f$ for the centered Gaussian distribution function and density with variance $v$. Theorem `gaussianCDFInterval` proves that $H(t)=tF(t)+vf(t)$ integrates $F$. Substituting $t=-1/2-x$ in the chapter’s harm bound gives $2[H(-1/2)-H(-3/2)]$. With $v=1.09$, this yields 0.3561829032. Direct integration in R agreed within $6\times10^{-17}$.

Every intermediate harm rate is attainable too. Choose the shared-noise construction with probability one minus p and the rank-rotation construction with probability p, independently of the baseline. Theorem `mixHarmCouplings` shows that this preserves each common observable distribution, including the joint distribution of baseline and each arm outcome. The harmed fraction equals p times the sharp upper bound.

Theorem `binaryGainShareRange` shows what the two marginal outcome distributions reveal about individual gains. Consider a binary outcome where 1 is favorable. If its probability is 0.4 under control and 0.6 under treatment, the average gain is 0.2. The fraction who personally gain can be anywhere from 0.2 to 0.6. Every value in that range is compatible with the same marginal distributions and hence the same quantile treatment effects. The proof constructs the fractions who gain, lose, succeed under both treatments, or succeed under neither.

For equation 3, offerContrast and waldByResponseType verify the finite-population decomposition of the Wald ratio. Under exclusion, offering treatment changes the outcome by the individual gain for a complier and by its negative for a defier. Using the same population weights under each offer gives the difference of the two effect totals divided by the difference of the two group shares. The statistical ratio requires a nonzero first stage. With no defiers and a positive complier share this equals the mean gain among compliers. Theorem randomizedOfferMean derives each observed arm mean from the joint masses under random assignment to that arm. Applied to uptake and the corresponding potential outcome, it supplies the link to observed groups under consistency and exclusion. Theorem monotoneWald removes the defier terms when an offer never reduces uptake. Positive complier mass then makes the observed Wald ratio the average gain among compliers.

Theorem `defierShareRange` quantifies what the two uptake probabilities imply about monotonicity. At a given latent type, let $p$ be uptake without an offer and $q$ uptake with an offer, with $p\le q$. Every defier takes treatment without the offer and declines it with the offer. Their share therefore lies between zero and $\min(p,1-q)$. The proof constructs all four response-type shares for every value in this interval. Integrating the upper endpoint over the chapter’s normal latent type gives 8.879%. The shared uniform draw gives zero defiers, and independent draws give 2.925%. All three designs have the same population first stage of 0.45882.

What if compliance type depends on the covariate that determines treatment gains? Keep the chapter’s uptake probabilities at every covariate and latent type. Allow the maximum feasible defier share only for the upper half of $X$, and keep monotonicity elsewhere. Each added defier is matched by an additional complier at the same profile, preserving both uptake marginals. Theorem `matchedComplierDefierShift` proves that their gains cancel from the Wald contrast while the complier mean changes. In this construction 4.440% are defiers, 50.321% are compliers and the complier mean is 2.04411. Putting the same defiers in the lower half gives 1.95589. Both constructions retain the first stage of 0.45882 and the population Wald ratio of 2. These are two attainable examples.

The sharp range in this design is approximately **1.95580 to 2.04420**. Theorem `complierMeanUpperCertificate` bounds the complier mean by a proposed value $t$ using the largest possible contribution from gains above $t$. Theorem `complierMeanThresholdAttains` proves attainment. At a root of the bound equation, assigning the maximum feasible defier share wherever the individual gain exceeds $t$ and zero elsewhere gives a complier mean of exactly $t$. The allocation is measurable and respects each profile’s capacity. Let $s$ be the first stage and $h$ the maximum population defier share. Theorem `uniformGainExcess` integrates the positive part of the gain above $t$ over the uniform covariate. The integrand is zero up to $X=(t-1)/2$ and rises linearly thereafter, giving an average excess of $(3-t)^2/4$ for $1\le t\le 3$. The gain is independent of the latent uptake type, so the upper endpoint solves $s(2-t)+h(3-t)^2/4=0$. Theorem `uniformComplierEndpoint` proves the equation has exactly one solution between 2 and 3, namely $t=2+(\sqrt{s+h}-\sqrt{s})/(\sqrt{s+h}+\sqrt{s})$. With zero defiers allowed the endpoint is 2. R gives $t=2.044198$, corresponding to $X>0.522099$. Reflecting $X$ about one half preserves the uptake probabilities and changes each gain to four minus itself, giving the lower endpoint. These bounds retain the chapter’s gain function and both uptake probabilities at each profile while allowing the two potential treatment decisions to be coupled differently.

Theorem `complierMeanInterval` explains why the values between the endpoints are attainable. Randomly select one of the two endpoint assignments independently of the profile. Both assignments preserve the specified uptake probabilities, so the mixture preserves them too. Within the mixed complier group, the contribution from each assignment depends on its complier share. The proof gives the mixing probability for any requested mean in the interval, allowing the two shares to differ.

## Chapter 3. Graphs, identification and estimation

[Lean source](CausalEconometricsLean/GraphIdentification.lean). The theorem frontDoor proves the chapter’s front-door formula for finite treatment, mediator and latent-confounder supports. The assumed factorization lets the mediator depend on treatment and the outcome mean depend on the mediator and the latent confounder. With positive treatment shares and positive mediator probabilities in each arm, adjusting the observed cell means for treatment recovers the outcome averaged over the population confounder distribution. Averaging again over the intervention-specific mediator distribution yields the intervention mean. The proof starts from this factorization. The recursive soundness result and its assumptions are given below.

In “General ID Algorithm,” the question is whether we can recover $P(Y\mid\operatorname{do}(X=x))$ from $P(V)$. Theorem [`identifyQueryComplete`](CausalEconometricsLean/IDCompleteness.lean) proves that ID returns a formula exactly when such recovery is possible for every finite observed state space. For each state space, the same function of the observed table and the assignment must work for every admissible model.

We number vertices in increasing topological order. Treatments belong to the graph. Outcomes form a nonempty set disjoint from treatment. Each vertex has a normalized, nonnegative conditional distribution given its observed parents and its primitive disturbances. These disturbances are finite and independent. Two distinct vertices can share one only if a bidirected edge joins them. Every observed cell has positive probability.

On success, `formulaRecovers` verifies the expression returned by ID. On failure, `hedgePrecludesRecovery` uses two models with four states per vertex. Both give the same positive observed table. For every treatment assignment, at least one joint outcome cell has different intervention probabilities across the two models. This rules out any recovery function for the whole class. The proof leaves open whether two states per vertex always suffice for this construction.

Equation 2 also holds with a continuous latent confounder. The theorem frontDoorLatentLaw integrates over any latent probability law and sums over finite treatment and mediator levels. This covers the Gaussian confounder used in the simulation under its stated factorization and positive cell probabilities. Numerical integration of the specified logistic risks gives a causal risk difference of 0.05467825 and a naive population difference of 0.15745030. In the discussion of equation 3, report the latter as 0.1575 to four decimals.

Theorem `frontDoorTargetSupport` clarifies the positivity assumption for a single intervention mean. If fixing treatment to a given arm can produce a mediator value, we need the outcome regression for that value in every observed arm with positive share. A mediator value that never occurs under the intervention contributes zero, so its missing outcome mean elsewhere can be assigned any value. For a contrast, we apply this check to both interventions. The chapter’s stronger all-cell condition suffices for both at once.

Theorem `frontDoorMissingCellRange` gives a binary example where one missing cell matters. Treatment equals a fair hidden bit. The mediator is always zero under control and is a fair coin under treatment. Everyone observed has outcome zero. If we treat everyone, half the population previously in the control arm receives treatment, and half of that group draws mediator one. Their outcome risk at mediator one can be any number from zero to one. Within this model family, every population risk difference from zero to one quarter gives exactly the same observed treatment, mediator and outcome table.

How much does the missing cell matter? Suppose mediator uptake is zero among controls and $m$ among treated people, and treatment prevalence is $p$. Theorem `frontDoorSingleCellBounds` gives the range of the binary front-door contrast as the missing risk varies from zero to one. Its width is $(1-p)m$. With $p=m=1/2$ and all observed risks zero, the interval is $[0,1/4]$. We ran the chapter’s R estimator on four rows with control–mediator counts $(2,0)$ and treated–mediator counts $(1,1)$. Its empty-cell check returned `NA`, as intended.

For any finite mediator, `frontDoorMissingCells` gives the exact range of the front-door contrast when missing binary-outcome risks can each vary freely from zero to one. The coefficient of each missing risk is its treatment-arm share times the change in probability of its mediator value between the two interventions. The width of the range is the sum of the absolute values of these coefficients. To attain the lower endpoint, set missing risks with negative coefficients to one and those with positive coefficients to zero. Reversing those choices attains the upper endpoint, and interpolating between them gives every intermediate contrast.

Can all of these missing risks vary independently in an actual front-door model? Theorem `frontDoorCompletionWitness` constructs one model for each choice. Give the hidden type the observed treatment distribution and let natural treatment equal that type. Generate the mediator from the observed treatment-specific probabilities. For each type and mediator value that occurs naturally, use the observed binary outcome risk. In every other cell, choose any risk in $[0,1]$. Lean verifies that every choice gives the same full observed table, and that intervening on treatment gives exactly the weighted contrast used in the bounds. Thus the endpoints are attainable within the front-door model allowing this hidden type.

Conversely, `frontDoorModelCompletion` takes any finite hidden-type front-door model with positive treatment shares and binary outcome risks. Within each natural treatment group, average the type-specific outcome risk for each mediator value. These averages lie between zero and one, reproduce the observed outcome mass in every cell, and give the model’s intervention means when inserted into the front-door sum. This places every such model inside the missing-cell bounds, including models with more hidden types than treatment levels.

The same bounds cover the continuous confounder in the R simulation. In `frontDoorLatentCompletion`, each natural treatment group weights the distribution of the hidden variable by its probability of taking that treatment. Averaging the mediator-specific outcome risk under this distribution gives a risk between zero and one, including for mediator values absent from the group. The completed risks reproduce both the observed outcome masses and each intervention mean. Treatment and mediator have finite support, each treatment has positive population share, and the hidden variable may have any probability law.

[Executable ID algorithm](CausalEconometricsLean/GraphID.lean). With vertices supplied in topological order, the implementation removes nonancestors, enlarges the intervention when appropriate, and factors the graph into bidirected districts. Lean verifies the two example runs. For the front-door graph, the output sums over mediator values and uses three observed factors: the mediator probability given treatment, the marginal treatment probability, and the outcome probability given treatment and mediator. The theorem frontDoorValue evaluates the returned expression on any normalized finite joint table and proves equality with equation 2 at each treatment and outcome value. Its inner treatment sum uses the population treatment shares while the outer mediator probabilities use the intervention arm. For the bow graph, the recursion reports the full treatment–outcome district and its outcome-only subdistrict as the failure witness. The implementation distinguishes this failure from reaching its recursion limit. For the chain W → A → Y, upstreamIntervention checks that ID adds W to the intervention once fixing A cuts the only path from W to Y. Theorem upstreamValue verifies the corresponding finite probability calculation for supported W values. The outcome law at fixed A is constant across W, so averaging over W yields the same outcome law. For any finite sequence of conditional probability ratios, prefixChain verifies that the product recovers the final joint mass when the initial mass is one and the denominators are positive. For the implemented kernel constructor, districtProduct proves that grouping the factors by a partition of the vertices preserves their product. On the causal-model side, latentDistrictFactorization proves that independent finite latent vectors across districts allow the truncated structural likelihood to be summed within each district separately, after fixing observed values and intervention inputs. Within-district disturbances may be dependent. Theorem districtUpdate proves the cancellation step: when successive observed prefix masses factor over districts and only the newly added vertex’s district changes, their ratio equals that district’s kernel ratio. Only the preceding prefix needs positive probability. Theorem districtChain extends this calculation across any finite vertex ordering. Starting with a district factor of one, multiplying the observed ratios for that district alone recovers its final factor, even if other districts’ vertices occur between its vertices. Theorem latentPrefixChain derives the single-district update property for local likelihoods averaged over normalized finite latent distributions. Adding a variable contributes a likelihood term only to its assigned district. Theorem marginalHistory shows that summing a complete finite latent-mixture table over all future observations recovers the marginal probability of the recorded history. Each successive conditional distribution must sum to one, and may depend on the full past and the latent state. This step also covers histories of probability zero. Theorem observedHistoryValue verifies the implemented sum-out expression on a finite latent-mixture table: summing any ordered list of distinct future coordinates gives the probability of the fixed past. For any finite graph with distinct vertices, noInterventionValue verifies the implemented no-intervention branch for any outcome subset. It returns the observed joint distribution summed over the other vertices, and sumCoordinatesPerm proves that their elimination order does not affect the result. Theorem stagedMarginal verifies that discarding variables before a recursive call and marginalizing additional variables afterward gives the same table as a single sum over their union, provided no variable is eliminated twice. It applies to intermediate symbolic kernels as well as joint distributions. Theorem ancestralResponse proves the structural justification for restricting interventions to a set containing all its parents. At each fixed joint disturbance realization, any solution on the restricted set agrees with the full-model response there when both interventions agree on the set. This allows shared disturbances and requires the causal parents to precede their children. Theorem ancestorSearchSound verifies one direction for the actual search: each returned vertex has a directed path to a target entirely within the supplied subgraph, including the zero-length path for a target itself. Theorem ancestorSearchComplete proves the converse. Every round either reaches a parent-closed set or adds a previously unseen vertex. The implemented round limit therefore suffices, and the search returns exactly the vertices with a directed path to a target inside the subgraph. Theorem districtReachable verifies the same search on bidirected edges. Starting at any vertex in the subgraph, it returns precisely that vertex and all vertices joined to it by a bidirected path within the subgraph. An isolated vertex forms a singleton district. Theorem districtCover verifies that every input vertex appears in the returned district list after duplicate searches are removed. Theorem districtOverlap proves that any two entries sharing a vertex have exactly the same members, using symmetry of bidirected paths. Theorem districtOrder verifies that each returned district lists its vertices in the supplied graph order. Consequently uniqueDistrict proves that each input vertex belongs to exactly one district even when districts are compared as ordered lists. Theorem districtRestriction proves that removing intervention vertices can split districts, and each district in the smaller graph lies in exactly one original district. Lean verifies that when a nonempty remaining graph has a single district, that district contains all remaining vertices. The lookup used by ID returns its unique containing district in the original graph. When ID recurses on that district, it includes at least one intervened vertex alongside the remaining vertices. Lean also proves that the selected district has strictly fewer vertices than the current graph, so this recursive step reduces graph size. Two other branches keep the graph fixed. Enlarging the intervention and recursing on each factor of a district product both strictly reduce the number of vertices outside the intervention. For a nonempty graph, restriction to a proper ancestor set also reduces graph size. With n current vertices and r outside the intervention, the integer n² + r decreases under each of these reductions. Lean proves that the executable never exhausts its recursion allowance when every intervention vertex belongs to the current graph and the allowance exceeds n² + r. This bound applies separately to each factor in a district product. Under the same conditions, `identifyOnlyHedge` proves that the executable either returns an expression or reports a pair of vertex sets as a hedge. A failed district lookup is impossible throughout the recursion, including when no vertices remain outside the intervention. Theorem `reportedKernelWitnesses` supplies the two causal models for every reported pair. Theorem `identifySound` covers every successful branch.

Theorem `reportedHedgeStage` traces each reported pair back through the recursion. The smaller set lies strictly inside the larger one. The larger set is one bidirected district, as is the smaller set whenever it is nonempty. For a nonempty outcome set disjoint from treatment and contained in the graph, `reportedInnerNonempty` proves that the inner set always contains a vertex. The proof follows the targets through ancestor restriction, intervention enlargement, district factorization and recursion within a containing district. Theorem `reportedCommonTargets` gives a path interpretation. There is a nonempty set of targets inside the smaller set. Every vertex in the larger set has a directed path to one of those targets within the larger set. For vertices in the smaller set we can choose paths entirely inside that smaller set. Different vertices may reach different targets, and the recursive targets can differ from the original outcomes. Theorem `reportedForestEdges` selects one outgoing arrow per vertex outside the target set and none at the targets. The selection uses an original graph edge at each step. Starting inside the smaller district, each chosen arrow stays inside it. In a finite acyclic graph this gives nested directed forests with exactly the same roots. The theorem verifies the edge selection. A general nonidentification proof must still relate the roots and removed vertices to the original intervention query and construct compatible causal models.

Theorem `augmentResponse` verifies the causal argument for enlarging an intervention. After fixing the original treatment vertices, the algorithm searches the remaining graph for ancestors of the outcomes. We may also fix any or all remaining nonancestors to arbitrary values. For each realization of the disturbances, the original and enlarged interventions give identical outcomes. The proof uses the algorithm’s actual ancestor search and assumes that parent labels precede child labels and each equation depends only on its directed parents once disturbances are fixed.

Theorem `forestRootParity` checks the binary structural equations used in a hedge construction. Each vertex adds its incoming parent bits and incident latent edge bits modulo two. Each nonroot passes its value to one successor. When all equations hold, the root values sum to zero modulo two. If interventions override some equations, the sum of the root values equals the sum of the discrepancies at the overridden equations. Each latent bit cancels because it enters twice. This identity holds for every assignment of the latent bits.

Theorem `districtNoiseSupport` shows which vertex disturbances the hidden edge bits can generate in a connected district. Every pattern with an even number of ones is attainable. Switching the bits along a path changes its two endpoints, while the two changes at each internal vertex cancel. Choosing paths to a common vertex lets us assemble any required even pattern. For independent fair edge bits, all input vectors have equal probability. Theorem `additiveFiberCount` shows that each attainable output of an additive map has the same number of input vectors. Thus the resulting vertex disturbances are uniform over the even patterns.

Theorem `forestObservationSupport` characterizes the observable vectors themselves. A proposed set of vertex outcomes satisfies the binary structural equations for some hidden bits exactly when an even number of roots have outcome one. Subtracting the incoming parent contributions from the proposed outcomes gives the disturbances required at each vertex. Their sum modulo two equals the observed root parity. Thus the parity check is sufficient as well as necessary in a connected district.

Theorem `additiveObservationMass` gives the normalized probability. Draw a uniform input from a finite additive group and record its image under an additive map. If the map has $m$ possible observations, each has probability $1/m$. Hence two such models with the same observable support agree on every observation probability, even if they use different numbers of hidden bits. Applying this result to a particular pair requires verifying the two observation maps and their common image.

Theorem `forestSolution` makes the binary model a deterministic function of its disturbances. Evaluate the vertices in an order in which every parent precedes its child, adding the parent values and the local disturbance modulo two. The resulting vector satisfies every structural equation. Any other proposed vector satisfying those equations for the same disturbances agrees at every vertex.

The map `forestObservation` takes the hidden edge bits as input and returns the observed outcomes. Lean verifies that adding two input assignments modulo two adds their outcome vectors modulo two. Theorem `forestObservationRange` identifies its image exactly as the vectors with even root parity when the district is connected. With independent fair edge bits, the probability calculation above therefore applies directly to this forest model.

Theorem `completedInnerObservation` compares both models on the same set of observations. Generate the inner vertices with the smaller model and draw the remaining vertices independently and uniformly. Suppose a full vector is attainable in the larger additive model exactly when its inner coordinates are attainable in the smaller model. With uniform hidden inputs, Lean proves that the two models assign the same probability to every full vector, including vectors with probability zero. Theorem `sharedRootObservationLaw` establishes the comparison for two finite connected binary forests whose roots coincide. Partition the larger vertex set into inner and outer vertices. If all roots are inner vertices and both forests have the same inner roots, their parity tests use exactly the same coordinates. The completed smaller forest and the full forest then assign equal probability to every joint observation, regardless of how many hidden edge bits each uses.

Theorem `forestInterventionSupport` shows what happens when we fix any nonempty set of vertices in the larger connected binary forest. Every outcome vector agreeing with the fixed values now satisfies the intervention equations for some assignment of hidden bits. To see why, start with the disturbances required by the proposed outcomes. Adjust one disturbance at a fixed vertex to make their sum even. Its original equation has been replaced by the intervention, so this adjustment preserves all required outcomes. In particular, if a root remains free we can realize odd root parity, which was impossible under observation.

Theorem `outerInterventionRootWitness` distinguishes the models using only the inner roots. Fix any nonempty set of outer vertices at any specified values. In the larger connected forest some hidden-bit assignment produces exactly one inner root with outcome one. In the completed smaller model the intervention leaves the inner equations intact. Every hidden-bit assignment there gives even inner-root parity. The joint root outcomes can therefore distinguish the models under this intervention despite their observational agreement when the forests share roots. This concerns a joint distribution; the result alone does not establish a difference in any particular root mean.

Theorem `routeParityToOutcomes` treats the case in which the roots are upstream of the queried outcomes. Take a finite acyclic subgraph avoiding the intervention in which every vertex reaches an outcome. Inject the root bits at their respective vertices and zero elsewhere. We can choose one outgoing arrow at each non-outcome vertex and add incoming bits modulo two. The joint outcomes then reveal the parity of the injected roots, even when paths merge or one root lies on another root’s path. Theorem `reportedOriginalPaths` locates these paths through the full ID recursion. For every reported pair, the two districts have nonempty common targets. Each such target reaches an original outcome along a directed path lying entirely outside the original treatment set. The proof tracks both target reachability and containment of the remaining vertices at every recursive call.

Theorem `factorTargetPaths` handles the recursive step that changes the outcomes under study. When ID factors the current graph into districts, each recursive call takes a district as its new target. The algorithm has already checked that every remaining vertex reaches a current target. If the current targets reach the original outcomes and the remaining graph excludes the original treatment vertices, concatenating the paths proves the same property for every vertex in the new district.

Theorem `reportedInnerUntreated` proves that the original intervention leaves every vertex in the reported inner district untouched. This holds through all recursive changes to the intervention. Theorem `reportedOuterTreated` proves the complementary result across the full recursion. The reported outer district lies inside the original graph and contains at least one original treatment. Together these facts show that the original intervention hits the larger forest and leaves the inner forest untouched.

Theorem `enlargementPreservesTreatmentHit` handles the branch that adds nonancestors to the treatment set. Suppose the child reports an outer district within the current graph that contains a treatment from the enlarged set. At least one of its vertices was already treated before enlargement. Otherwise the paths from the outer vertices through the reported roots to the current outcomes would avoid every previous treatment. All those vertices would be ancestors, so none would qualify for enlargement.

Theorem `factorPreservesTreatmentHit` handles district factorization. Suppose a connected outer set meets the selected district and also contains a vertex outside that district. It must contain a vertex treated in the parent call. If every outer vertex were untreated there, the whole connected set would lie in one district of the untreated graph. Its shared vertex would force that district to be the selected one, contradicting the presence of an outside vertex.

Theorem `reportedRoutedForest` makes a single choice of roots and arrows for both districts. Those very roots have paths to the original outcomes avoiding the original treatments. For the hidden edges, `districtPathsToRoot` verifies that any chosen root in a single district can be reached from every district vertex using only bidirected edges of the input graph and staying inside the district. We can therefore use the same reference root for both hidden-edge graphs.

The construction `graphBinaryDistrict` connects the graph search to the binary model. Given a single district and selected arrows that stay inside it, the model uses the district’s vertices as observed variables and one hidden bit per bidirected edge within the district. Lean verifies the topological order of the chosen arrows and the hidden-edge connectivity using the original graph. The model construction does not require adding edges.

For any hedge returned on a valid query in a topologically ranked graph, `reportedBinarySupports` constructs both binary models. Each model uses the vertices and bidirected edges of its reported district. The theorem gives one nonempty list of root labels in the smaller district and proves that in each model the attainable observations are exactly the vectors with even parity on those labels. The same roots have directed paths to the original outcomes avoiding treatment.

Theorem `reportedRootIntervention` applies the original treatment set to those same two models. For every assignment to the treatments, the outer district admits an outcome vector with odd parity on the reported roots. Every vector satisfying the inner district’s intervention equations has even parity there. Before intervention the two supports obey the same root-parity condition. Thus the difference after intervention is on the shared roots of the actual reported pair. When the roots differ from the queried outcomes, the routing equations below carry this difference to the outcomes.

Theorem `originalOutcomeChannel` constructs the routing equations on the actual ancestors of the queried outcomes after removing the original treatment vertices. Every reported root belongs to this domain. Every chosen arrow is an original directed edge with untreated endpoints. For any assignment of source bits on this domain, adding incoming bits modulo two gives an outcome vector whose parity across the queried outcomes equals the total source parity. To carry only the root signal, set all other source bits to zero.

Theorem `reportedOutcomeParity` now combines the two reported district models with one set of routing equations, for the original query. Each shared root injects its own binary forest value at the vertex with the same label. For every treatment assignment, the larger model admits an odd parity among the queried outcomes’ routing bits. Every solution in the smaller model has even parity there. The event uses only outcome coordinates. Vertices on both a forest and a route carry a forest bit and a routing bit. This theorem compares attainable intervention outcomes. A full probability statement also needs the observational law of the augmented variables and the intervention law on those variables.

Theorem `augmentedObservationLaw` verifies the probability calculation when we retain the full forest observations and append routing bits. If the two finite models assign equal probability to each forest observation and their routing maps agree on attainable observations, the joint probabilities of forest and routing observations agree too. For a specified forest vector, exactly one routing vector can accompany it. The theorem allows the two models to have different numbers of equally likely hidden assignments.

Theorem `reportedOutcomeProbability` gives an intervention probability comparison for the reported models. Under any assignment to the original treatments, the event that the queried outcome routing bits have odd parity has positive probability in the larger model and zero probability in the smaller model. Hidden bits are independent and fair. The function `districtDoResponse` cuts incoming arrows to treated vertices, fixes their values, and evaluates the other equations in topological order. Theorem `districtDoRange` proves that its possible outputs are exactly the solutions to the intervention equations.

The same theorem now compares observational probabilities on the original vertex set for those very models. Each district supplies its own forest bits, with independent fair bits at vertices outside the district. Theorem `fullDistrictSupport` proves that a full assignment is attainable precisely when the shared root labels have even parity. Theorem `fullDistrictLaw` proves equality of the normalized probability of every full assignment, jointly with any common deterministic routing function of that assignment. The intervention comparison uses the outcome routing coordinates and applies to every assignment of the original treatments. These binary witness models have restricted observational support.

For the bow graph, bowNotIdentified proves the failure of identification by constructing two binary causal models. Both give the same full joint distribution of observed treatment and outcome, with every observed cell positive. Under intervention, their average effects are 1/4 and 1/2. Any rule using only the observed distribution must return the same answer for both models. With equally frequent latent types and treatment equal to type, the observed risks are 1/4 under control and 3/4 under treatment. Allowing each unobserved response risk to vary from zero to one gives a sharp average effect range from −1/4 to 3/4. Every rational value in the interval is attained, including zero.
Theorem `bowPopulationRange` allows any treated share and any two observed binary outcome risks. If the treated share is $p$ and the observed arm risks are $r_0,r_1$, the lowest compatible effect is $p(r_1-1)-(1-p)r_0$. The highest is exactly one risk-difference unit larger. Every real effect between them is possible. To move a fraction of the way across the interval, set the untreated group’s missing treated risk to that fraction and the treated group’s missing control risk to its complement.

Theorem `backDoorModelValue` verifies the observed-confounder example from the joint table to the intervention distribution. The algorithm runs on X → A, X → Y and A → Y. Its expression first recovers each baseline frequency and the outcome probability within each treatment and baseline cell. At a chosen treatment level it averages those outcome probabilities over the original baseline distribution. That treatment level needs support only at baseline values with positive mass.

Theorem `frontDoorModelValue` verifies the three-node front-door example from input to output. We construct the observed table by summing over a hidden common cause of treatment and outcome. The mediator depends only on treatment, and the outcome depends on the mediator and hidden cause. For normalized finite tables with positive treatment and mediator probabilities, Lean runs ID on this graph, evaluates the expression it returns, and proves that the result equals the intervention probability for each outcome value. The proof derives the required observed margins from the model.

Theorem `kernelDistrictValue` checks the expression the algorithm builds when extracting a district. At each selected vertex, suppose the observed probability of the preceding variables factors across districts, and adding the vertex changes only its own district’s factor. The proof evaluates the generated sums, divisions and product: the other factors cancel from each ratio. A preceding joint probability must be nonzero wherever the algorithm divides by it. This step applies also when a recursive call starts with an already constructed kernel.

Theorem `latentJointPrefix` derives the district factorization for a finite latent model. Suppose the districts have independent disturbances and each observed variable’s likelihood uses its own district’s disturbance. At any fixed observed history, summing over all joint disturbance assignments gives the product of the separate district sums. The proof allows different vertices to share a disturbance within their district and allows districts to alternate in the observed order.

Theorem `extractedDistrictFactor` checks the product across the entire selected district when vertices are numbered in topological order. Starting from district mass one, the contributing ratios telescope to the final district factor, even when its vertices are interleaved with other districts. This connects the evaluated algorithm expression to the final factor under the stated prefix factorization, locality and support assumptions.

Theorem `jointHistoryPrefix` starts with one full joint table generated by normalized sequential likelihoods and a finite latent mixture. For any split into earlier and later variables, summing over the later coordinates yields the likelihood of the earlier values in the original assignment, averaged over the latent state. The later coordinates must be distinct and disjoint from the earlier ones. This verifies the prefix marginal calculation for the initial table without dividing by a history probability.

Theorem `intervenedHistoryPrefix` checks the same marginal calculation after a deterministic intervention. At each step a policy may retain the original assignment mechanism or set the next variable using the observed history. Later variables respond to the assigned value. Summing over all future values gives the probability of the earlier history under that policy, including zero for earlier histories incompatible with its assignments. This establishes marginalization for a supplied intervention model. Showing that an observational formula identifies that model requires the graph assumptions.

Theorem `extractedLatentDistrict` connects the two results. If the input table’s prefix marginals agree with the finite independent-disturbance model and the conditioning prefixes have positive mass, evaluating the extracted formula gives the selected district’s local likelihood product averaged over its own disturbance. District factorization and cancellation both follow inside the proof. Theorem `marginalLatentMixture` proves that for a finite disturbance distribution, summing out observed variables and averaging over hidden disturbances can be done in either order. Thus a prefix marginal can be computed within each disturbance realization and then averaged. For the initial joint table, `idHistoryMarginal` proves the prefix condition directly for a finite latent mixture of normalized sequential probability tables. Removing a prefix from the ordered vertex list leaves exactly its suffix. Evaluating ID’s marginal expression sums that suffix out and gives the likelihood of the prefix averaged over the hidden state. Theorem `idHistoryConditional` evaluates the next conditional probability. After a history of positive probability, each hidden state receives its original probability times the likelihood of that history, divided by the total probability of the history. These updated weights sum to one. The ratio used in the extraction step averages the next observation’s conditional probability with those weights. Theorem `recursiveHistoryPrefix` covers a recursive reduction that keeps an initial segment of the current vertex order. If the incoming expression represents a normalized latent history model, the reduced expression represents the same model stopped at the last retained vertex, for every assignment. This also covers repeated removals of suffixes. Retained ancestors can be interleaved with removed vertices, and recursive district extraction can change the input kernel. Theorem `interleavedHistoryMarginal` handles interleaving under an explicit factorization. For each hidden state, suppose the input table factors into the retained variables’ contribution and a sequence of normalized conditional probabilities for the removed variables. Those conditional probabilities may depend on the retained values. Summing out the removed variables leaves exactly the retained contribution averaged over the hidden states. Theorems `orderedLocalMarginal` and `parentClosedLocalMarginal` derive the cancellation from local mechanisms. At a fixed disturbance value, keep a set of vertices that contains all their parents. Changing any removed vertex leaves every retained factor unchanged. Summing over the removed vertices in topological order then cancels their normalized local factors, even when the two groups are interleaved. This proves the marginal identity for a table given as the product of those mechanisms. Theorem `searchedAncestorMarginal` applies this result to the ancestor search used by ID. If a parent in the current graph points to a retained vertex, following that edge and the retained vertex’s path reaches a target. The search therefore retains the parent as well. Starting from a finite mixture of local mechanisms, summing out the nonancestors gives the mixture of exactly the retained factors. Theorem `localMixturePrefix` derives each prefix marginal directly from the local mechanisms of a represented input table, even after removal leaves gaps in the vertex labels. Theorem `latentListDistrictProduct` then factors a prefix mixture across districts when the disturbances are independent across districts and each local mechanism uses its own district’s disturbance. Theorem `labeledDistrictChain` verifies the multiplication of conditional updates along this inherited order. An update belonging to another district leaves the selected factor unchanged. Multiplying the selected district’s own ratios by its starting factor gives its final factor. The argument assumes nonzero denominators and allows the final factor to be zero. Theorem `inheritedKernelValue` applies that multiplication argument to the expression ID actually emits. For any list of distinct vertex labels, if every prefix marginal equals the product of its district factors, extending the prefix changes only the owning factor, the selected factor starts at one, and the denominator prefixes have positive mass, the expression evaluates to the final selected factor. Theorem `modelDistrictExtraction` derives the prefix factorization and update conditions from the input model. Suppose the table is a mixture over independent district disturbances, each local mechanism uses only its district disturbance and earlier observed values, and the mechanisms are normalized. On supported prefixes, the emitted expression equals the product of the selected local mechanisms averaged over that district’s disturbance. The result permits gaps in vertex labels. Theorem `survivingDisturbanceDistrict` verifies the graph step in matching disturbances to districts after removal. Suppose the graph joins every pair of distinct children of a hidden cause by a bidirected edge. For any retained vertex set containing at least one child, exactly one district returned by the search contains all its surviving children. This includes hidden causes with only one remaining child. Theorems `regroupDistrictDisturbances` and `groupedDistrictWeightSum` verify the probability calculation for grouping independent finite disturbances. Group the disturbances assigned to each district into a vector. Every original joint state corresponds to exactly one set of district vectors, its weight is the product of the district weights, and each district weight sums to one over its states. Thus averaging any likelihood gives the same value before and after grouping. A district with no assigned disturbances contributes a single state with probability one. Theorem `computedDistrictMechanisms` constructs the local rules after grouping. If each original rule depends only on its own hidden causes and each shared cause joins its children by bidirected edges, the restricted rule uses only its computed district’s hidden state. It reproduces every original conditional probability and sums to one for every district state. The proof applies to any retained vertex list. Theorems `dependentDistrictProduct` and `dependentDistrictExtraction` allow the hidden state space itself to vary by district. The emitted formula therefore works with separate disturbance vectors of different lengths, including the single possible empty vector. The equal-state-space formulas follow as special cases. Theorem `districtExtractionJointLaw` shows that we can evaluate the extracted district using the original joint distribution of hidden states. Its likelihood depends only on the selected district. Independence and normalization let us sum out every other district, as proved by `districtExpectationLift`. Theorem `computedDistrictExtraction` connects this calculation to the graph search. For a model with independent hidden states indexed by the computed districts, the extracted kernel averages the product over exactly the vertices returned by the search, in their inherited order. Theorem `primitiveDistrictExtraction` also gives the formula in the original independent disturbances. It assumes a grouping and local rules that reproduce each retained mechanism. Under these assumptions, moving to the selected district drops the other observed mechanisms while preserving the primitive disturbance distribution. Theorem `graphModelDistrictExtraction` constructs this grouping from the graph. Each mechanism may use its own hidden parents. If any two distinct children of a hidden parent share a bidirected edge, its surviving children belong to the same district. The result applies to one extraction on any retained ordered vertex list satisfying the model and support assumptions. Theorem `identifyDistrictTerminal` checks the actual algorithm output when the untreated vertices form a district of the current graph and the preceding branch tests lead to extraction. With positive conditioning prefixes at every assignment, the returned expression sums the untreated mechanisms over the hidden causes and the unreported untreated variables. When the search finds a larger containing district, `identifyDistrictChildStep` proves the induction step. The child receives a correctly represented kernel and its ordered untreated vertex list equals the parent’s. Correctness of the child then gives correctness of the parent. Theorem `augmentInterventionValue` checks the effect of adding interventions. Once the original treatments are fixed, normalized mechanisms outside the outcome’s directed ancestors sum to one when integrated in reverse causal order. Fixing those variables therefore leaves the outcome marginal unchanged. Theorem `identifyAugmentStep` uses that equality to establish correctness of the executable augmentation branch whenever its recursive call is correct. Theorems `retainedModelSupport` and `supportedDistrictExtraction` derive the required positive denominators from full support of the original observed distribution. With nonnegative weights and mechanisms, each observed assignment has at least one hidden state giving it positive mass. Removing factors preserves that witness. Individual hidden states may assign zero probability to some outcomes. Theorem `identifyAncestorStep` checks the branch that restricts the graph to the ancestors of the outcomes. The child receives the marginal distribution on those ancestors. Restricting the treatments to that same set preserves the intervention distribution of the outcomes, so a correct answer from the child answers the original query. Theorem `graphDistrictFactorization` proves that the primitive intervention factors for all districts returned by the graph search multiply back to the retained distribution. The proof checks that every retained vertex occurs exactly once across those districts. Theorem `identifySplitStep` applies the factorization to the executable branch with multiple districts. If each recursive call returns its district’s intervention factor, multiplying the returned expressions and summing the unreported variables gives the outcome marginal. Theorem `identifySound` combines the branch proofs by induction over the recursion bound. Start with the observed joint distribution in a finite model. The vertices follow topological order, and the normalized, nonnegative mechanisms depend on their observed parents and their own hidden causes. Primitive disturbances have independent normalized distributions, shared causes join their children by bidirected edges, and the original observed distribution has full support. Whenever ID returns a formula, evaluating it at any assignment gives the outcome distribution under the specified intervention. The induction also covers recursive calls on represented kernels. The theorem makes a claim for successful returns at any recursion bound. For a query on the observed joint distribution, `identifyQuery` chooses the proven bound automatically. Theorem `identifyQueryResult` checks the possible returns for a nonempty set of untreated outcomes with treatments inside the graph. A formula evaluates to the intervention marginal. A hedge has a nonempty inner district and an outer district containing a treated vertex. The automatic bound rules out exhaustion, and the search cannot fail to locate a containing district.

Theorem `districtCallsValue` checks the step that combines successful recursive calls for separate districts. If each child formula gives its district probability at every assignment, the parent formula gives the sum of their products over the variables excluded from the target. The assignment condition matters because the parent evaluates its children again at each value it sums over. The proof follows the actual list of formulas returned by the calls.

Theorem `districtCallsIntervention` connects that product to the intervention model. Assume the surviving districts have independent disturbances and each recursive formula recovers its district’s likelihood averaged over its disturbance, with treated parents fixed at their assigned values. Lean verifies that the combined expression equals the result of averaging the full intervened likelihood over the joint disturbance distribution and summing out the nontarget coordinates. This supplies the district-combination step of a recursive correctness proof under its child hypotheses.

Theorem `restrictedTreatmentResponse` checks the treatment list passed to the ancestor branch. Keep the disturbances and inputs outside the current graph fixed. Restrict treatment to the ancestors returned by the search and retain the same assigned values there. Every target then has the same response as under the original treatment list. This holds for each disturbance realization, even when removing an assignment changes a discarded variable.

Theorem `reportedLawCannotRecover` spells out the statistical consequence of the binary hedge witnesses. The two constructed models give the same complete table of observational probabilities, including any shared deterministic routing of the observed bits. For the specified intervention, the outcome event has positive probability in one model and zero probability in the other. Any function of that table must give the same answer for both. This establishes the impossibility for these witness laws under the reported-hedge hypotheses. Theorem `hedgeWitnessZeroCell` records their support limitation. With nonempty roots, the assignment with one root bit set and every other bit zero violates the parity constraint and has probability zero.

For the two-variable bow graph, `positiveBowNonidentification` gives a separate example with full observed support. Let the shared cause $U$ and the outcome disturbance $B$ be independent fair bits and set $A=U$. In the first model $Y=B$. In the second, $Y=B$ when $A=U$ and $Y=1$ otherwise. Each of the four observed pairs has probability $1/4$ in both models. Fixing $A$ to either value gives $P(Y=1)$ of $1/2$ in the first model and $3/4$ in the second. Lean counts all four equally likely disturbance assignments and proves that a function of the observed table cannot recover both answers. Theorem `identifySound` establishes correctness for successful identification under the finite-model assumptions above.

Theorem `randomizedRootSupport` addresses the zero cells in the binary district construction. Its observational support consists of exactly the configurations with even root parity. Choose one root and flip its bit independently with probability strictly between zero and one. Every configuration is now attainable: for an odd target, flip the chosen root of the corresponding even configuration. If the outcome of interest is the root parity itself, `rootFlipContrast` shows that the difference in odd-parity probabilities is multiplied by $1-2\varepsilon$, where $\varepsilon$ is the flip probability. A biased flip therefore preserves a nonzero difference.

For the downstream forest, `noisyForestChannel` verifies that once the source bits are fixed, each possible output vector corresponds to exactly one vector of local noise bits. Independent flips with rates strictly between zero and one therefore give all output vectors positive conditional probability. The parity at the sinks equals the source parity plus the noise parity modulo two. Theorem `independentParityContrast` shows that each independent flip multiplies the difference between the two odd-parity risks by $1-2\varepsilon$. A finite sequence preserves a nonzero difference when none of the rates is one half.

For the combined observational table, `noisyForestConditionalLaw` constructs a normalized, strictly positive conditional distribution over downstream configurations given the source bits. Theorem `randomizedDistrictJointLaw` shows that applying the same root flip and the same downstream kernel to equal district laws gives equal joint probabilities. Each joint cell has positive mass because one of the two possible flip values takes its district configuration back to even parity. This calculation assumes the common district laws and routing kernel.

Theorem `districtDoRootFlip` places the flip inside the structural equation for a root of the district forest. The root must have no outgoing forest edge and must be outside the treatment set. For every assignment of treatments and hidden edge bits, the modified equations give exactly the original response with that root bit flipped. Taking an empty treatment set gives the observational case. This supplies the same local modification in both regimes.

Theorem `coupledForestIntervention` gives a joint system of local equations when district and routing paths share vertices. Each vertex carries two bits. The first follows district parents. The second follows routing parents and may read the first bit at the same vertex. Both forests must respect one topological order. For every assignment of disturbances and every intervention fixing both bits at the treated vertices, the equations have exactly one solution. This establishes a common structural model for the two layers.

Theorem `reportedPositiveRootTable` starts with a hedge actually reported by the ID algorithm. It finds a common untreated root that is a sink in both district models. If both values of its independent flip have positive probability, the two models give the same observational table on the original vertex set and every configuration has positive probability. Variables outside each district are padded with independent fair bits. This result checks the district coordinate of the construction.

Theorem `reportedPositiveRootContrast` keeps the same two models throughout the comparison. They have identical positive observational tables after the common root flip. Under any fixed treatment assignment, the probability of odd root parity before the flip is one half in the larger district model and zero in the smaller one. Applying an independent flip with probability one quarter therefore gives probabilities one half and one quarter. This distinguishes the models at their roots. For these same models, Lean constructs a common route along directed edges outside the treatment set to the outcomes in the query. For every district response and every realization of routing noise, the parity among those outcomes equals the root parity plus the noise parity modulo two. With zero routing noise the outcome probabilities are therefore one half and one quarter. With independent noisy routing, the earlier flip calculation gives the attenuation.

Theorem `independentNoiseParity` verifies the joint noise distribution used in this calculation. With independent binary flips of probability $\varepsilon_v$ strictly between zero and one, all noise vectors have positive probability and their probabilities sum to one. The probability of even noise parity minus the probability of odd noise parity equals $\prod_v(1-2\varepsilon_v)$. For example, flips with probability one quarter at each of $k$ routing vertices multiply the outcome contrast by $2^{-k}$.

Theorem `reportedPositiveJointTable` combines the observational calculations for a reported hedge. For the same two district models and the same route to the queried outcomes, every joint configuration of district bits and routed bits has equal, positive mass in the two models. When the flip probabilities sum to one, the full table also sums to one. The proof counts each hidden assignment once and uses the fact that flipping one bit permutes the possible configurations. The conditional distribution of routed bits sums to one for each district configuration, and evaluating it at the response to any particular noise vector recovers the probability of that vector. For that same route, `routedOutcomeRisk` averages the indicator of odd outcome parity over every hidden assignment and every downstream noise vector. If the initial odd-root probability is $p$ and the probability of even noise minus the probability of odd noise is $b$, the outcome probability is $[1-(1-2p)b]/2$. The combined calculation uses four equally likely draws independent of the hidden edge bits and the routing noise. Exactly one draw flips the designated root bit. Theorem `quarterFlipRoutedRisk` averages the original outcome indicator over these draws as well. With the two pre-flip root risks of one half and zero, the resulting outcome probabilities are one half and $1/2-b/4$.

Theorem `reportedPositiveNonrecovery` combines these results for a hedge reported by ID. Fix independent flip probabilities of one quarter at the selected root and each routing vertex. The two constructions give the same strictly positive, normalized joint observational distribution. For every treatment assignment, no function of that distribution can return the queried odd-outcome probability for both constructions. An identical input would require an identical answer, but the outcome probabilities differ by $2^{-k}/4$ with $k$ routing vertices.

Two locality checks connect the district equations to the graph supplied to ID. In `districtPrimitiveLocality`, changing a hidden edge bit can enter the local equations only at its endpoints. Two distinct vertices sharing that input must therefore be joined by a bidirected edge. In `districtParentLocality`, assignments that agree on the directed parents of a vertex give the same parent contribution at that vertex in the selected forest. These statements concern the local equations. A change can still reach other vertices through descendants.

Theorems `pairedNodeKernelProperties` and `pairedKernelProduct` translate the two-bit structural equations into the probability factors used by ID. Given the parents and disturbances, the first equation fixes one bit and the second uses it to fix the other. Exactly one of the four possible pairs receives probability one. When both equations read only their permitted inputs, the factor has the hidden-input and parent restrictions required by ID. Multiplying these factors over the untreated vertices gives one exactly when all their equations hold. This calculation also applies with an empty treatment set.

Theorem `witnessPrimitiveLaw` puts the hidden inputs of either district construction into a single independent product distribution. Bits for bidirected edges and padding are fair. The root and downstream noise bits flip with probability one quarter. Each input distribution and the full product sum to one. Only an edge bit has two distinct children, and its endpoints are joined by that bidirected edge in the original graph. Theorem `witnessPrimitiveProduct` verifies the probability of each complete assignment, including the separate factors for edge bits, padding, the root flip and routing noise.

Theorem `witnessPrimitiveAverage` expands the expectation of any response under the ID disturbance weights into four sums over the hidden edge bits, padding, root flip and downstream noise. Each complete assignment occurs once. Theorem `districtObservationAverage` then groups edge and padding assignments by the district configuration they produce. Averaging a downstream response this way gives precisely its expectation under the district table, including cells with multiple hidden assignments or none.

Theorem `witnessObservationEquations` checks the actual equations at each fixed hidden assignment. A proposed observation satisfies the district, padding and routing equations exactly when it is the configuration used in the positive joint table. Under treatment, `witnessInterventionEquations` fixes the assigned district vertices and cuts their incoming edges. The remaining equations then select exactly the district response and the routed outcome used in the intervention risk calculation. Both identities allow the private root flip and an arbitrary vector of downstream noise bits.

[Local probability factors](CausalEconometricsLean/HedgeKernels.lean). We represent each vertex by two bits. The first records the district response or an independent fair bit outside the district. The second carries the response toward the outcomes. Outside that route we give the second bit probability $1/2$ for each value. Theorem `kernelProperties` checks normalization, nonnegativity and the restrictions on observed parents and hidden inputs. Theorem `observationLaw` averages the product of these factors over the primitive disturbances. For $m$ vertices outside the route, the resulting cell probability is $2^{-m}$ times the probability in the earlier joint table. The same factor appears in both models.

[Intervention probabilities](CausalEconometricsLean/HedgeIntervention.lean). We remove the factors for treated vertices and hold both of their bits fixed. Theorem `interventionRisk` proves that summing the remaining product over the event of odd outcome parity gives the previously calculated risk. Theorem `equalOutcomeMeans` shows that if two outcome marginals agree at a fixed treatment, every statistic of those outcomes has the same expectation. The odd-parity indicator distinguishes the two models. Thus `reportedKernelWitnesses` establishes a difference in the very outcome marginal used by the soundness theorem.

Theorem `positiveWitnessChild` applies to any pair of finite models that already give the same strictly positive observational distribution. Suppose an intervention gives different probabilities for an event in the two models. Add a binary child with the same response probabilities in both models, one probability when the event occurs and another when it does not. If both probabilities are strictly between zero and one, every extended observational cell stays positive. If the probabilities differ, the intervention also gives different probabilities for the child.

Theorem `positiveBowChain` extends this example to a downstream binary outcome. Add any finite chain after $Y$. At each link, both parent values give probabilities strictly between zero and one for the child, and the two probabilities differ. The models still assign the same positive probability to every observed history. Under a fixed treatment, the difference between their final outcome probabilities equals one quarter times the product of the probability differences along the links. For instance, if each of two children copies its parent with probability 0.75, the difference at the final child is 1/16. Observing every intermediate variable therefore still leaves that intervention probability unidentified in this family of graphs.

Does hidden confounding still prevent identification if treatment is possible for everyone? In `overlappingBowEffects`, the hidden binary confounder is equally likely to be zero or one. The chance of treatment is 1/4 in the first group and 3/4 in the second. Both outcome values have positive probability under either treatment in either group. Every observed treatment–outcome cell has probability 1/4, so the observed risk difference is zero. Yet for any proposed causal risk difference strictly between −1/3 and 1/3, the proof constructs outcome probabilities giving exactly that effect in both groups. Even knowing that the causal risk difference is constant across the hidden groups leaves its sign undetermined. The converse theorem `overlappingBowBounds` shows this interval is sharp under the stated assignment probabilities, common risk difference, strictly positive outcome probabilities and observed table.

How does this range change with treatment assignment? Theorem `symmetricBowIdentifiedSet` allows the treatment probabilities in the two equally prevalent groups to be $1-p$ and $p$, with $1/2<p<1$. Both observed arms still have outcome risk 1/2, and the causal risk difference $d$ is common to both groups. With strictly interior outcome probabilities, the exact range is $|d|<(2p-1)/(2p)$. For treatment probabilities 0.4 and 0.6, the radius is 1/6. For 0.25 and 0.75, it is 1/3. The proof gives the two untreated outcome risks that reproduce the observed table for every effect inside the interval.

Theorem `heterogeneousBowIdentifiedSet` allows the treatment effect to differ between the two equally common hidden strata. With treatment probabilities $1-p$ and $p$, where $1/2<p<1$, a uniform observed treatment–outcome table, and strictly interior outcome risks, the sharp range for the population risk difference is still $|d|<(2p-1)/(2p)$. For example, at $p=3/4$ every effect strictly between $-1/3$ and $1/3$ is attainable. Allowing heterogeneous effects leaves both endpoints unchanged in this model.

For the binary forest models constructed when ID reports a hedge, `districtDoResponseAdd` proves that flipping a given set of hidden bits changes the post-intervention response by the same bit pattern under every treatment assignment. In the proof we combine two inputs by adding their bits modulo two. Taking the second treatment input to be zero isolates the change due to the hidden bits. With equally likely hidden inputs, `districtDoTranslatedLaw` gives the corresponding probability statement. To compare two treatment assignments, compute which output bits flip when the hidden inputs are zero. Every response pattern under the first assignment has exactly the same probability as its flipped pattern under the second. The equality also holds for the parity of any selected outcome bits. If both even and odd parity occur under a fixed assignment, `districtDoParityMass` proves that each has probability $1/2$. This uses uniform hidden bits and the additivity of the parity readout. For every hedge reported under the graph and query assumptions above, `reportedExactOutcomeProbability` applies this calculation to the routed outcome event itself. The two constructed models give the same observed law. Under every treatment assignment, the probability of odd parity among the queried routing coordinates is exactly $1/2$ in the outer model and zero in the inner model. These results concern the constructed models.

The worked bow example in manuscript commit `3f1e1fd` uses `overlappingBowEffects` at $t=0$ and $t=1/2$. The effects are zero and $1/4$, and each observed cell has probability $1/4$ in both models. For any number of independent observations, `bowSampleError` proves that every estimator based on those observations has expected absolute error of at least $1/8$ in at least one model. The constant estimate $1/8$ attains this bound in both.

## Chapter 4. Applied graph workflow for smoking cessation

[Lean source](CausalEconometricsLean/SmokingCessation.lean). Say we have two people with the same baseline covariates. We make the same predictions for both. In scoreBias we work out the conditional bias of the augmented inverse-probability contrast at this profile, holding the predictions fixed. The fitted propensity has to lie strictly between zero and one. In scoreCorrect we get zero bias if we have the right propensity or if we have both outcome means right. We still have to justify the identifying assumptions for quitting smoking and work out a standard error.

What if we get both models wrong? Suppose we cut both errors in half. As long as we stay away from propensities of zero and one we should think of the conditional bias as being of second order in the size of the errors. We give the exact calculation in scorePerturbation. Now average over finitely many profiles. Take the root mean square error in the propensity. For each arm divide the error in the outcome mean by the fitted probability of that arm. Combine the two and take the root mean square again. Multiply the two root mean squares to get a bound on the absolute average bias. See populationScoreBiasBound. For the standard error, oracleScoreVariance proves that averaging independent scores computed with the true models divides their common variance by the sample size. For models fitted on the same participants, fittedScoreDecomposition gives the exact change in the sample mean relative to using the true models. It consists of the average product of the two model errors, a term involving observed treatment minus its true probability, and a term involving outcome residuals and errors in the inverse weights. The logistic score equations let us subtract any linear combination of the fitted features from the combined outcome error in the first two terms. Clipping the fitted probabilities introduces a separate correction. In the R fit the probabilities ranged from 0.04687 to 0.74930, so none were clipped. The largest absolute mean feature times treatment residual was below 1e-12.

How much difference do we get in the standard deviation if we use the fitted scores in place of the true scores for the same people? For each person take the difference between the two scores. Add up the squares and divide by the sample size less one, as in R. Take the square root. In fittedScoreSDBound we show that this bounds the absolute change in the sample standard deviation. For the reported standard error divide once more by the square root of the sample size. Next we give the two error conditions we use for inference.

For the interval in “Estimation with AIPW,” let $D_{ni}$ be the fitted score for observation $i$ minus its score under the true regressions. Suppose the true scores are independent and identically distributed, with mean $\psi$ and finite, positive variance. The [companion proof](oracle-clt/OracleCLT.lean) allows all fitted scores to use the same sample. The two error conditions are
$$
\frac{1}{n}\sum_{i=1}^n D_{ni}^2 \xrightarrow{p} 0,
\qquad
\frac{1}{\sqrt n}\sum_{i=1}^n D_{ni} \xrightarrow{p} 0.
$$
The first condition controls the typical squared score error. Theorem `scoreSpreadLimit` uses it to prove consistency of the fitted score variance. The second makes the mean error negligible at the scale of the central limit theorem. Theorem `scoreSEFormula` verifies the divisor $n-1$ in R’s sample variance. With both conditions, `fittedRowCoverage` proves that the interval using the fitted sample standard deviation divided by $\sqrt n$ has limiting coverage $P(-z\leq Z\leq z)$ for a standard normal $Z$ and a fixed critical value $z\geq 0$. This gives 95% for the 0.975 quantile.

We derive both conditions for the regressions in “Estimation with AIPW.” Assume independent, identically distributed observations and a fixed finite set of baseline profiles. Each profile has positive population probability in each arm. The outcome has finite second moment. The logistic model gives the true quitting probability in each profile. These probabilities lie in the closed interval $[0.01,0.99]$. The interacted linear model gives both true conditional mean weight changes. We assume measurable fitted scores.

How accurately must we fit the regressions? Let $A$ indicate quitting, $Z$ contain the logistic features and $W$ the baseline outcome features, both with intercepts. Write $\hat p$ for the raw logistic probability and $\hat m$ for the fitted outcome at the observed treatment. Let $\mathbb P_n$ denote the sample average. The [numerical condition](oracle-clt/ProfileInference/Equations.lean) is
$$
n^{1/4}
\begin{pmatrix}
\mathbb P_n[Z(\hat p-A)]\\
\mathbb P_n[W(\hat m-Y)]\\
\mathbb P_n[AW(\hat m-Y)]
\end{pmatrix}
\xrightarrow{p}0.
$$
Each average must approach zero faster than $n^{-1/4}$ in probability. By `RowAccuracy.ofTolerance` and `rootTolerance`, a sufficient check is that every absolute average is at most $1/\sqrt n$ with probability tending to one. The bound uses the specified units of each column. A fixed tolerance for changes in deviance does not by itself verify this rate.

The [interaction equations](oracle-clt/ProfileInference/Equations.lean) give the least-squares equations for quitters. Subtracting them from the main equations gives the equations for continuing smokers. To allow numerical error, `scoreCorrection` [constructs a small adjustment](oracle-clt/ProfileInference/Correction.lean) to the profile residuals that reproduces the observed feature scores. A linear right inverse on the range of the design transpose preserves the convergence rate even with redundant columns. We [group the observations by profile](oracle-clt/ProfileInference/Sampling.lean) and apply the strong law to the observed shares. Some cells can be empty in small samples. Each share eventually stays above a positive constant almost surely.

The [prediction bounds](oracle-clt/ProfileInference/Rates.lean) control the linear predictors even when several coefficient vectors give the same fit. Monotonicity of the logistic function first gives consistency. Its slope then stays bounded away from zero near the true predictors. From any subsequence we extract a further subsequence on which the logit and outcome prediction errors multiplied by $n^{1/4}$ converge almost surely to zero in every profile. Clipping cannot increase the probability error. The [arm calculations](oracle-clt/ProfileInference/Arm.lean) combine these rates with treatment imbalances and outcome residuals to prove both score conditions on the training sample itself.

Let $\psi$ be the population mean of the profile-specific contrasts and $\sigma$ the standard deviation of the true score. With $\sigma>0$, [`smokingApproxCoverage`](oracle-clt/ProfileInference.lean) proves the coverage limit above and
$$
\sqrt n\,\widehat{\mathrm{SE}}\xrightarrow{p}\sigma,
\qquad
\frac{\widehat\psi-\psi}{\widehat{\mathrm{SE}}}\xrightarrow{d}N(0,1).
$$
The standard error estimates the sampling scale of the fitted contrast. The causal interpretation also requires the chapter’s identification assumptions.

What if a feature perfectly predicts treatment? [`separationNoExact`](oracle-clt/ProfileInference/Existence.lean) proves that a direction strictly separating the arms rules out an exact finite logistic solution. Theorem `checkedRuleExists` proves that we can meet the positive tolerance in every sample. Both losses are bounded below. A large score would let us reduce the loss by a fixed positive amount by moving along one coordinate. Close enough to the infimum, all scores must therefore be small. Continuity lets us select the first passing fit from a countable dense sequence. This gives a measurable rule using only the first $n$ observations. [`CheckedRule.coverage`](oracle-clt/ProfileInference.lean) proves the limits for every such rule under the population assumptions above. The countable search serves only to establish existence.

For example, take 50 controls with a single feature equal to $-1$ and 50 treated observations with that feature equal to $1$. Set all outcomes and the intercept to zero. At logistic slope $b$, the mean slope score is $-1/(1+e^b)$. It never vanishes at finite $b$. At $b=3$ its magnitude is 0.04743, below the tolerance 0.1. This example concerns numerical fitting. A population with deterministic treatment at each profile would violate overlap.

In the [R check](output/profile-score-equations.md), all 1,566 complete cases had distinct baseline profiles. We therefore observe only one arm per profile in this sample. The largest absolute mean equation was $1.01\times10^{-12}$, below $1/\sqrt{1566}\approx0.02527$. Tightening the logistic convergence tolerance changed the estimate and standard error by less than $10^{-12}$ kg each. These checks concern the observed fit. They cannot verify the asymptotic rate for R’s stopping rule or finite-sample coverage.

I get 403 people who quit and 1,163 who continued to smoke when I run the chapter from source on causaldata::nhefs_complete. For these 1,566 complete cases I get an adjusted difference of 3.293 kg. The standard error is 0.4981 kg and the 95% interval is [2.317, 4.269] kg. How many sufficient adjustment sets do we get if we add the bidirected edge in the sensitivity analysis? We get zero.

How much could the 63 missing follow-up weights change the crude comparison? Suppose each group's missing mean weight change differs from its observed mean by at most $B$ kg. Theorem `missingOutcomeContrastRange` proves that the full-cohort crude difference can move in either direction by up to $(25/428+38/1201)B$ kg. Every value in that range is attainable under this assumption. The observed means were 4.52508 and 1.98450 kg. Erasing their 2.54058 kg difference requires $B$ of at least 28.21 kg (rounded), with the missing quitters gaining less and the missing continuing smokers gaining more at the threshold. This calculation concerns the unadjusted comparison. The adjusted causal estimate requires a separate analysis of missing outcomes.

For a baseline-adjusted sensitivity analysis, we used all 1,629 baseline profiles. We fit the chapter's interacted linear outcome model on observed outcomes and a logistic model for missing follow-up on all participants, with the same treatment interactions and nine baseline covariates. We predicted both models under quitting and continued smoking for everyone. With missing and observed participants assigned equal conditional mean outcomes within each arm and profile, the standardized contrast was 3.35818 kg. The standardized missing fractions were 0.05046 and 0.03307. If the two conditional missing means can each differ from the observed mean in their own arm and profile by up to $B$ kg, `standardizedMissingRadius` proves that the largest change in either direction is $(0.05046+0.03307)B$ kg. Opposite shifts in the two arms attain the endpoints. A bound of about 40.20 kg first allows zero in this fitted sensitivity analysis. The result is conditional on the working regressions and excludes sampling uncertainty. The chapter's 3.29 kg AIPW estimate targets the complete cases.

We interacted each baseline covariate with treatment. The least squares residuals are therefore orthogonal to the features within each arm. Suppose we regress the inverse weights on these features too. In armCorrection we show that we can use just the residuals from this regression in the augmentation. I get 3.38605 kg from regression alone. Doing the calculation both ways in R I get −0.09775 kg for those who quit and −0.00440 kg for those who continued. I divided each correction by the number of people in both groups combined. Add the first correction and subtract the second and we get 3.29270 kg.

Theorem `observedScoreDerivative` differentiates the individual AIPW score with respect to both predicted means and the logistic linear predictor, where clipping is inactive. Theorem `clippedObservedScoreDerivative` covers the clipping rule in the R code away from either cutoff. Inside the clipping interval both outcome and propensity derivatives contribute. Strictly outside it, the clipped probability is locally constant, so only the two outcome derivatives contribute. In the chapter’s 1,566 complete cases, a stacked estimating-equation calculation used these gradients with the least-squares and logistic score equations to account for fitting both regressions on the same people. The resulting standard error was 0.50156 kg, compared with 0.49807 kg from the chapter’s score-only calculation. Both use the sample standard deviation convention and the same estimate of 3.29270 kg. Numerical differentiation of the mean score reproduced the analytic coefficient gradients to within four billionths. This comparison checks the calculation on these data; it does not establish interval coverage.

What if a fitted quitting probability equals 0.01 or 0.99 exactly? Theorem `scoreAtClipBoundary` holds the two outcome predictions fixed and differentiates the observed score with respect to the raw probability. Moving farther beyond the cutoff has derivative zero. Moving back into the retained interval has the ordinary inverse-weight derivative. These slopes can differ when the observed outcome differs from its prediction. In the chapter’s complete-case fit every probability was strictly inside the interval.

Did clipping affect the refitted bootstrap standard error? We regenerated the chapter’s 999 resamples with seed 4071 and refit the quitting model in each. All fits converged. Fitted quitting probabilities across the resampled rows ranged from 0.0177945 to 0.9426325, so clipping changed none of the bootstrap scores. Theorem `clippingMargin` also gives a deterministic sensitivity check. If every fitted probability moves by less than the smallest distance to either cutoff, every row stays inside. The minimum distance exceeded 0.00779 across these refits and 0.03687 in the original data.

We also removed one participant at a time, refit both regressions, and averaged the new AIPW scores over the remaining 1,565 people. All 1,566 fits converged. The delete-one jackknife standard error was 0.51568 kg, and the largest change in the point estimate after a single deletion was 0.13857 kg. The jackknife pseudovalues had correlation 0.99948 with the analytic influence values from the stacked equations. Theorem `jackknifeRefitVariance` verifies that the sample variance of the pseudovalues divided by the sample size equals the usual variance formula based on the leave-one-out estimates. These refits assess sensitivity to individual observations in the complete-case analysis.

We tested the nominal 95% interval in a simulation calibrated to the chapter. Each sample drew 1,566 baseline profiles with replacement, simulated quitting from the fitted logistic model, and generated weight changes from the fitted arm means with independent normal noise of standard deviation 7.424 kg. The population effect under this design was 3.38605 kg. Across 1,000 samples the refitted interval covered it 945 times (94.5%, Monte Carlo standard error 0.72 percentage points). The interval using the true models covered it 949 times. Theorem `oracleProfileSecondMoment` verifies the conditional second moment underlying the exact oracle sampling standard deviation of 0.46110 kg. The mean oracle standard error was 0.46199 kg. This simulation assumes correct working models and complete-case sampling. [Simulation source](report/chapter4-coverage.Rmd) · [Rendered results](output/chapter4-coverage.md).

On the same 1,000 samples we deliberately omitted the baseline covariates from one or both regressions. Using a constant propensity with the correct outcome model gave a mean estimate of 3.386 kg and 93.7% interval coverage. Using only arm means for the outcome with the correct propensity gave 3.381 kg and 95.7% coverage. With both reductions the estimate averaged 2.548 kg and coverage fell to 53.2%. Theorem `constantPropensityScoreSum` explains the last case: a constant inverse weight multiplies residuals whose sum is zero in each arm. The augmentation vanishes, leaving the unadjusted difference. The generating law gives a population unadjusted difference of 2.541 kg, or a bias of −0.845 kg relative to the known effect.

Why did the constant-propensity interval undercover in this simulation? Under the calibrated linear outcome model, the population score-only standard deviation at the chapter’s sample size is 0.43022 kg. Accounting for the two fitted outcome regressions gives a first-order sampling standard deviation of 0.45693 kg. Theorem `balancedRegressionWeightGap` checks the comparison to the oracle inverse-weighted score (0.46110 kg). In each arm, the regression weights balance the fitted features. Under constant residual variance, their reduction in residual variance relative to inverse weighting is proportional to the weighted mean squared difference between the two weights. The simulation report checks both balance equations and both variance identities numerically.

We also estimated the regression-adjusted standard error separately in every simulated sample. Theorem `regressionMeanFitDerivative` uses the differentiated least-squares equations to express the contribution from fitting the coefficients as a weighted residual. The sample calculation adds the treated contribution to the predicted gain and subtracts the control contribution. The mean standard error increased from 0.42806 to 0.45710 kg. Both intervals used the same point estimate in every sample. The adjustment gained coverage in 14 samples and lost coverage in zero, raising coverage from 93.7% to 95.1% (paired Monte Carlo standard error of the change, 0.37 percentage points).

When only the logistic quitting model was correctly specified, accounting for nuisance fitting moved the estimated uncertainty in the other direction. With arm means as outcome predictions, the mean score-only standard error was 0.49718 kg. Using the derivatives of the logistic fit and both arm means gave 0.46491 kg, compared with a simulated sampling standard deviation of 0.47626 kg. Coverage was 95.7% and 94.4%, respectively. Theorem `logisticSlopeCovariance` explains the sign of the logistic contribution: at the true interior propensity the expected derivative in the logistic predictor is minus the covariance of the augmented score with the treatment residual. A centered finite difference refitting all nuisance parameters for each of the first 20 observations of replicate one agreed with the analytic influence values within $1.2\times10^{-8}$.

For a finite population of baseline profiles, `clippingTailBias` gives the exact bias when the raw propensity is correct. Only profiles below the lower cutoff or above the upper cutoff contribute. Each retains its population weight. Within either tail, the contribution depends on how far clipping moves the propensity and on both outcome prediction errors. Profiles exactly at a cutoff contribute zero.

The R estimator clips treatment probabilities to [0.01, 0.99]. Theorem `clippedPropensityDrift` gives a population example where clipping matters even with an exactly fitted propensity. Suppose treatment probability is 0.005, both true outcome means are zero, and the fitted means are one for treatment and zero for control. After clipping to 0.01, the expected AIPW contrast is 0.5, although the true contrast is zero. This establishes a possible source of persistent bias. In the actual NHEFS fit, the 1,566 fitted probabilities ranged from 0.04687 to 0.74930, so clipping changed zero observations.

The companion theorem `biasedIntervalCoverage` shows that coverage tends to zero if the estimate converges in probability to the wrong value and the interval half-width converges in probability to zero. In the clipping example, take both potential outcomes identically zero and use the fixed predictions above. For independent subjects the treated count is binomial, and each score equals one minus 100 times the treatment indicator. Summing the binomial probabilities gives exact coverage of 38.40% at 1,000 subjects and 0.00116% at 10,000 for the interval formed with 1.96 sample standard errors. These figures describe the constructed population. Theorem `binaryScoreSampleSE` verifies the finite-sample standard error used in that calculation. For scores $c+bA_i$ with observed treatment fraction $r$, the squared standard error is $b^2r(1-r)/(n-1)$ for $n>1$, including samples with no treated subjects. Theorem `clippedScoreIntervalLimit` proves its limiting coverage directly. The strong law for pairwise independent, identically distributed treatment indicators gives a treated fraction converging to 0.005. Consequently the estimate converges to 0.5 and its sample standard error vanishes. At any fixed critical value, coverage of the true zero effect tends to zero.

## Chapter 5. Sensitivity analysis

For the Cinelli–Hazlett sensitivity analysis, omittedVariableBias proves the squared change in the treatment coefficient when one confounder is added. Under the regression normal equations and positive residual sums of squares, it equals the residual outcome-to-treatment sum-of-squares ratio times rD × rY / (1 − rD). Here rD measures the share of residual treatment variation explained by the confounder, and rY measures its share of residual outcome variation after adjusting for treatment as well. Theorem equalStrengthThreshold solves for the smallest equal partial R-squared that permits enough bias to explain the estimate. The chapter regression gives t = 7.66494 with 1,550 residual degrees of freedom. The analytical threshold is 0.1766579, reproducing the reported 17.67%. The equal-strength threshold is one point on the sensitivity contour. Theorems `unequalPartialRSquared` and `feasiblePartialRSquared` give the rest. Write $b=t^2/df$. For a fixed $0<r_D<1$, the outcome strength required to explain the estimate is at least $b(1-r_D)/r_D$, with bias directed toward zero. In the chapter regression, a confounder explaining 5% of residual quitting variation would need to explain at least 72.02% of residual weight-change variation. At 10% the requirement falls to 34.11%. Below $r_D=b/(1+b)$, or 3.652% here, even a perfect residual outcome fit falls short. To bring the lower 95% confidence endpoint to zero, equal partial R-squared values scale the two residual sums of squares by the same factor. The conventional variance formula then changes only through the loss of one residual degree of freedom. Lean verifies the endpoint threshold, and both the analytical calculation and sensemakr give 13.474% for the chapter regression. For unequal strengths, benchmarkVariance gives the conventional slope variance multiplier df / (df − 1) × (1 − rY) / (1 − rD). Across all six benchmark rows the adjusted estimates exceed 3 kg. At three times smoking intensity the estimate is 3.181721 kg and the standard error is 0.450415 kg. The package benchmark interval uses the original 1,550 degrees of freedom for its critical value. Using 1,549 instead changes either endpoint by less than 0.000001 kg.

Theorem `robustnessCommonCap` clarifies the 17.67% robustness value. Suppose both partial R-squared values are at most 17%, but may differ. The largest normalized squared bias is then 0.03482, below the 0.03790 needed to remove the estimated effect. Lean proves the general threshold and that equality is attainable when both associations reach it. Recomputing the point-estimate threshold from the regression gave 0.17665790, matching `sensemakr` with `alpha=1`.

What if we bound the confounder’s association with quitting but leave its association with weight change unrestricted? For treatment partial R-squared $d>0$ and normalized critical margin $k$, `confidenceWorstOutcomeStrength` proves that the adjusted lower confidence endpoint is smallest at outcome partial R-squared $d/(d+k^2)$. Increasing outcome strength increases possible bias but also reduces residual variance. For this regression, a treatment association of 3.413% can bring the lower endpoint to zero if the outcome association is 93.216%. The book’s 13.47% calculation imposes equal strength on both associations.

Theorem `confidenceTreatmentThreshold` verifies that 3.413% is the minimum treatment-side strength for this regression. Write $s$ for the absolute treatment $t$ statistic divided by the square root of the residual degrees of freedom, and $k$ for the two-sided critical value divided by the square root of the residual degrees of freedom after adding the confounder. A positive treatment partial R-squared below one can bring the lower confidence limit to zero for some outcome association exactly when it is at least $(s^2-k^2)/(1+s^2)$.

We checked attainability by adding a constructed covariate to the chapter’s regression. Theorem `confounderCoordinates` gives its coordinates along three orthogonal unit directions: residual quitting, residual weight change after adjusting for quitting and baseline variables, and a direction perpendicular to both. In R we used the residual of a first-row indicator for the third direction, removing the original design and outcome residual first. At the preceding threshold, refitting with the constructed covariate gave a quitting coefficient of 0.22940 kg and a standard error of 0.11695 kg. The lower 95% limit was zero to numerical precision. This construction uses the observed outcomes to illustrate the sensitivity calculation.

[Lean source](CausalEconometricsLean/Sensitivity.lean). For outcomes bounded between zero and K, manskiSharp proves that every ATE in the book’s stated interval can be attained by a choice of the two missing group means, and that choices within the bounds cannot yield an ATE outside the interval. The interval has width K regardless of the treated share. The theorem pairwiseOdds checks the conversion from a marginal odds bound of Λ to a pairwise odds bound of Λ² at the same measured covariates. For an observed risk ratio r ≥ 1, eValueThreshold proves that the equal-strength bias factor reaches r exactly when the common strength is at least r + √(r(r−1)). Theorem `confounderRiskRatioBound` derives the bias factor within a measured stratum for a confounder with finitely many possible values. Suppose a confounder profile is at most a times as prevalent in the treated group as in controls, for every profile. Suppose the largest profile-specific risk is at most b times the smallest, which is positive. Holding the risk at each profile fixed and changing only the profile frequencies can then increase mean risk by a factor of at most $ab/(a+b-1)$. Theorem `standardizedRatioWeights` explains how the chapter’s fitted risk ratio relates to a population average. If we average both arm risks over the same profile distribution, their ratio is a weighted average of profile-specific risk ratios. Each weight is proportional to the profile frequency times its baseline risk. A common ratio therefore survives standardization exactly. In the chapter’s Poisson fit the common ratio is 1.217702. Setting every participant to quitting gives 192 fitted values above one, so some fitted arm means fall outside the probability scale. The revised book reports this limitation in commit `fa7dbc9`. Theorem `standardizedRiskRatioBound` connects that calculation to a causal risk ratio within the measured stratum. Under consistency and exchangeability given the full confounder profile, average each arm’s risk over the same population profile frequencies. If shifting from control to treated profile frequencies increases each arm’s mean risk by at most a factor B, then the observed risk ratio divided by B is a lower bound on this standardized causal risk ratio. Treatment effects can vary across profiles. Theorem `confounderRiskRatioSharp` gives a binary example attaining this bound. All treated participants and a fraction 1/a of controls have the high-risk profile. The two profile risks are 1 and 1/b in both treatment arms. At a = 2 and b = 3, treated risk is 1 and control risk is 2/3, giving an observed risk ratio of 1.5 entirely from the different profile frequencies. Theorem `unequalStrengthThreshold` also allows different strengths. For an observed risk ratio r > 1, fixing the first association at a permits the bias factor to reach r only if a > r. The second association must then be at least $r(a-1)/(a-r)$. At the chapter’s rounded risk ratio of 1.218, a first association of 2 requires a second of at least about 1.558. These numbers describe combinations that the assumed bias factor permits. Theorems oddsWeightInterval and inversePropensity verify both directions of the marginal odds-to-weight conversion. The theorem marginalFromPairwise proves the reverse comparison for any latent probability distribution at fixed measured covariates. A pairwise odds bound of Γ implies a marginal odds bound of Γ when the nominal propensity is the mean treatment probability. Thus a marginal bound of 1.5 covers the Rosenbaum model at 1.5, and permits pairwise odds ratios up to 2.25.

Weight change can be negative. Theorem `manskiArmRanges` allows the missing treated and untreated potential-outcome means to have separate ranges $[L_1,U_1]$ and $[L_0,U_0]$. With treated share $p$ and observed contribution $b$, every contrast from $b+(1-p)L_1-pU_0$ through $b+(1-p)U_1-pL_0$ is attainable. A common range $[L,U]$ therefore gives width $U-L$, including when $L<0$. The endpoints require substantive justification for the unobserved outcomes.

For the matched-pair signed-rank test, matchedSignBounds converts the assignment odds bound into the conditional sign probability interval. Theorem signedRankUpperTail proves that increasing every positive-sign probability increases the upper-tail probability under a shared uniform-draw construction. With independent pair assignments, the worst case therefore uses Γ/(1+Γ) in every pair. Numerical convolution of the independent Bernoulli rank contributions, retaining tied average ranks, yields upper-tail probabilities of 0.03261 at Γ = 1.50 and 0.29228 at Γ = 1.75. The chapter’s normal approximations are 0.03339 and 0.29054. Theorem `signedRankTailStep` verifies the convolution step, including ties at the observed sum. An independent positive sign adds its rank, shifting the tail cutoff down by that rank. The exact 5% crossing is 1.535667, compared with 1.534268 under the normal approximation. Both place the crossing between grid values 1.50 and 1.75. Theorem `matchedBaselineOdds` allows unequal baseline assignment odds within each pair. If their ratio for the higher-outcome member is $o$ and hidden bias can multiply or divide it by $\Gamma$, the maximal positive-sign probability is $\Gamma o/(1+\Gamma o)$. Among the 403 pairs, the median larger-to-smaller fitted odds ratio is 1.001 and the maximum is 4.56. Using the fitted ratios as fixed baseline odds gives a diagnostic crossing of 1.5481.

Why does zsb_bounds sort the outcomes? Pick any weights in the unrestricted intervals and calculate the weighted mean. Give everybody above this mean the largest weight we allow for that person. Give the others the smallest. Can the mean go down? In boxMeanScan we show it can only stay the same or go up. Going down the sorted list and trying each cutoff we get every such allocation, even with ties. Change the signs of the outcomes and we can also get the lower bound. I tried 72 examples with up to nine observations. For each I tried every combination of endpoints. Both bounds from the book’s R function agreed to within 1e-12.

### Fitted sensitivity bounds

For the marginal sensitivity model, fix an odds multiplier $\Lambda\geq1$ and set $\tau=\Lambda/(1+\Lambda)$. Consider one arm. Let $A$ indicate membership, $p(X)$ be its probability and $q(X)$ a candidate conditional quantile. Write $\mathbb P_n$ for the sample mean and $\rho_\tau(r)=\max(0,-r)+\tau r$. The [loss identity](oracle-clt/ProfileInference/Quantile.lean) in `upperEq` gives the following expression for the R function `qb_upper`.
$$
\widehat U(q)=
\frac{\mathbb P_n[AY/\widehat p]+(\Lambda-1/\Lambda)R_n(q)}
     {\mathbb P_n[A/\widehat p]},
\qquad
R_n(q)=\mathbb P_n\!\left[A\frac{1-\widehat p}{\widehat p}
  \rho_\tau(Y-q(X))\right].
$$
The first term in the numerator is the nominal inverse-weighted outcome. The second depends on the fitted quantile only through the value of the weighted loss. Two minimizers therefore give the same endpoint whenever the denominator is positive. Lean uses zero for a ratio with zero denominator. Under overlap the probability of an empty arm tends to zero.

What makes the population bound sharp? Within each profile and arm, let $F$ denote the conditional outcome distribution. If $F(q^-)\leq\tau\leq F(q)$, [`Conditional.centered`](oracle-clt/ProfileInference/QuantileTies.lean) splits the observations tied at $q$ between the two one-sided slopes of the loss. The resulting mean slope is zero. [`Conditional.sharp`](oracle-clt/ProfileInference/QuantileWeights.lean) uses those slopes to construct weights that give the profile its population mass. They attain the largest weighted outcome allowed by the odds bounds and these balance equations. At any other cutoff the same loss formula gives an upper bound, which may be wider.

For the ATE, [`sharpUpper` and `sharpLower`](oracle-clt/ProfileInference/Sensitivity.lean) give the maximum and minimum contrast over pairs of calibrated arm weights. The upper endpoint adds the treated upper bound for $Y$ to the control upper bound for $-Y$. Reversing the outcome signs and negating the sum gives the lower endpoint.

Can the two sets of weights come from a single assignment model? For finite outcome support, [`jointWeights`](oracle-clt/ProfileInference/Coupling.lean) constructs a joint distribution of treatment and both potential outcomes in each profile. We split the mass at the two allowable extremes of the control-to-treatment odds and couple the outcome margins within each part. Adding the parts preserves both observed arm distributions and both reweighted potential-outcome distributions. The assignment odds satisfy the chapter’s restriction at every pair with positive mass. The separate arm optimization and convergence proofs allow integrable real outcomes.

### Consistency with estimated probabilities

We draw independent observations from the same distribution. We have a fixed finite number of profiles, each with positive probability, and integrable outcomes. We assume the logistic model for the propensity is correct with finite predictors. We require each average logistic score to go to zero in probability. For each arm and either sign of the outcome we can fit a true conditional quantile at every profile with a linear predictor. We need a measurable endpoint. How accurately do we have to minimize the quantile loss? Divide by the full sample size. We allow an error going to zero. It suffices to compare with the population predictor.

Under these conditions [`ateEndpoint`](oracle-clt/ProfileInference/Sensitivity.lean) proves convergence in probability to the corresponding sharp weighted contrast. We use the same observations to fit both models and compute the endpoint. We need neither unique coefficients nor a positive density at the quantile. For an individual arm, `upperConsistent` also permits a misspecified linear quantile if the population loss slopes balance the fitted features. Its limit can then exceed the sharp upper bound.

The [sampling proof](oracle-clt/ProfileInference/QuantileSampling.lean) uses five averages per profile. They measure profile frequency, arm frequency, the arm outcome total, the loss at the population predictor and a slope of that loss. All use the full sample divisor. The strong law gives their limits. The logistic equations then give consistent fitted probabilities. To see why the sample minimizer can vary, let $R_n$ be the loss at the population predictor, $V_n$ the returned loss and $\delta_n$ the optimization tolerance. Once every arm and profile is represented, `valueBracket` gives
$$
R_n-B_n(2R_n+\delta_n)\leq V_n\leq R_n+\delta_n.
$$
Here $B_n$ sums the absolute errors in the weighted profile slopes, each divided by its fitted odds weight, arm frequency and $\min(\tau,1-\tau)$. These denominators have positive limits and $B_n$ tends to zero in probability. The two bounds have the same limit. This argument avoids a uniform convergence assumption over an unbounded coefficient space.

We can check the solver against an unknown benchmark coefficient vector $c$. Suppose the dual scores lie in their permitted intervals. If the normalized primal minus dual objective and all absolute column residuals are at most $t$, [`DualCheck.compare`](oracle-clt/ProfileInference/QuantileGap.lean) bounds the excess loss over $c$ by $t(1+\sum_j|c_j|)$. Theorem `Fit.ofDual` applies this check with a tolerance that vanishes in probability.

In an [exact two-profile example](output/chapter5-quantile-endpoints.md), the profiles have equal mass and treatment probabilities 0.25 and 0.75. At $\Lambda=1.5$ the regression using the profile indicator gave the calibrated interval $[1.2583,1.8208]$. Dropping that indicator from the quantile regression widened it to $[0.925,2.175]$. Both endpoints of the calibrated interval were attainable. The largest discrepancy in a margin of either joint distribution was below $4\times10^{-16}$.

On NHEFS the fitted bounds at $\Lambda=1.5$ were $[1.035,5.725]$ kg. Across 44 fits, the largest absolute normalized objective discrepancy was $5.81\times10^{-16}$ and the largest absolute normalized column residual was $1.92\times10^{-15}$. These checks concern the observed sample. They cannot establish correct specification or a convergence rate for the software. [R source](report/chapter5-quantile-endpoints.Rmd).

### Coefficients and bootstrap intervals

Now hold the total weight fixed in a stratum. In thresholdMaximizes we show how to get the sharp upper bound in this finite problem. We still give the largest weights above the cutoff and the smallest below. What about somebody right at the cutoff? Here we may need a weight in between to get balance. To see how much, take the conditional quantile at Λ/(1+Λ). If the two weights differ we need the equivalent of a fraction 1/(1+Λ) at the upper weight. In quantileBalances we show that by interpolating for ties we get just the nominal mean weight. Does it matter which of the tied observations gets more weight? Subtract the fitted quantile and each of them contributes zero to the weighted residual sum. For weights balancing this quantile we check the numerator in qb_upper in R. See quantileResidualBound.

For the weighted quantile regression, `quantileFitConsistency` proves that the fitted parameter converges to the target if the empirical loss converges uniformly, the optimization error vanishes, and the population loss separates the target from parameters outside every neighborhood. Theorem `quantileRiskRight` checks one way this last condition arises at a fixed covariate value. With normalized nonnegative weights, raising the cutoff from q to t increases the weighted quantile loss by at least (t − q) times the excess of the weighted fraction at or below q over the target quantile level. Theorems `quantileRiskLeft` and `quantileRiskMargin` establish separation on both sides at a fixed covariate profile. Let $F(q^-)$ be the weighted fraction strictly below $q$ and $F(q)$ the fraction at or below it. If the target level lies strictly between them, moving the cutoff to $t$ increases risk by at least $|t-q|$ times the smaller of the two gaps to the target level. Thus the cutoff is unique even with ties. For example, with mass 0.4 at zero, 0.4 at one, and 0.2 at two, the median is one. Moving it down one unit raises median loss by 0.1. Moving it up one unit raises loss by 0.3. This supplies a scalar separation condition for a discrete outcome. Coefficient consistency also requires separation over the predictor class.

For the reported bound itself, `quantileBoundLossIdentity` shows why nonunique minimizers are harmless. Its numerator is the nominal inverse-weighted outcome sum plus $(\Lambda-1/\Lambda)$ times the minimized odds-weighted quantile loss. Any coefficients attaining the same minimum give the same endpoint. The observed design has rank 15 out of 15 in each arm (403 quitters and 1,163 continuing smokers). Full rank alone does not guarantee a unique quantile fit. Across both arms, both signs of the outcome and all 11 sensitivity levels, the loss representation agreed with `qb_upper` to within $10^{-15}$.

Theorems `inverseOddsError` and `estimatedOddsRiskGap` quantify the effect of estimating the arm probabilities used by qb_upper. Suppose the fitted and true probabilities are all at least c > 0 and their largest difference is δ. For every candidate predictor, replacing the true probabilities changes the average weighted loss by at most δ/c² times the average of an envelope that bounds the absolute losses for all candidates. Thus if that average stays bounded, uniform consistency of the probabilities transfers uniform convergence of the true-weight loss to the fitted-weight loss.

Theorem `quantileEndpointLimit` gives another sufficient condition for endpoint consistency. Assume the weighted losses converge uniformly, the solver’s excess loss vanishes, the population loss attains its minimum, and the nominal outcome and weight averages converge with a positive limiting denominator. Then the fitted endpoint converges even if the coefficients alternate among distinct minimizers. On the NHEFS data, the Barrodale–Roberts and Frisch–Newton solvers gave arm endpoints within $3.6\times 10^{-12}$ across all 44 comparisons. This checks sensitivity to the solver on the observed sample.

For the table’s interval at a fixed sensitivity level, `boundIntervalCoverage` proves that if each endpoint misses its population bound in the adverse direction with probability at most 2.5%, the reported interval contains the entire population identified interval with probability at least 95%. The two endpoint estimates may be dependent. The 1,000-refit calculation below shows why interpolation can exceed that error rate.

For the reported largest grid value with a positive lower endpoint, `nestedQuantileObjectives` shows why the fitted bounds widen. Both residual penalties in the upper-bound objective increase with Λ, and minimizing over the same linear predictors preserves this ordering. The lower bound uses the negative outcome. In all 1,000 saved bootstrap samples, the estimated lower ATE bound fell and the upper bound rose at every step across the 11 grid points. Their pointwise percentile endpoints inherit the ordering. Theorem `gridPositiveTail` shows that if the population lower bound first reaches zero or below at a given grid point, reporting a positive lower endpoint there or farther along requires a one-sided coverage error at that first point. Its error probability is therefore bounded by the error rate at that point. This reasoning concerns the positive-effect threshold. Simultaneous coverage of both bounds across the entire grid is a separate claim.

Theorem `quantileCoefficientMargin` extends the scalar quantile argument to regression coefficients for finitely many covariate profiles. Suppose a change in a coefficient is recoverable as a weighted sum of changes in fitted quantiles. If the absolute recovery weights are bounded by $C$ times the profile masses times their quantile margins, the absolute coefficient change is at most $C$ times the increase in population loss. For example, consider two equally frequent profiles with a binary predictor and a conditional outcome distributed one unit below, at, and one unit above its median with probabilities 0.2, 0.6 and 0.2. Moving the first fitted median down one unit and the second up one unit changes the slope by two. Median loss rises by 0.3, attaining the bound with $C=1/(0.5\times0.3)$. This supplies a sufficient separation condition for a finite-profile regression. Its positive margins are assumptions about the outcome distribution.

For the observed data, `quantileDualMargin` gives a direct check on uniqueness. At each fitted residual of zero, the dual score can lie anywhere between the two one-sided slopes of weighted quantile loss. If these scores balance all regressors and lie strictly inside their intervals on a full-rank set of rows, every coefficient change raises the loss. In the 44 original-sample fits (two arms, two outcome signs, eleven sensitivity levels), each had 15 residuals within $10^{-8}$ of zero. These 15 rows had rank 15 in every fit. Solving the balance equations gave a smallest distance to either endpoint of 0.00305 after dividing by the row weight. These numerical checks support unique original-sample fits. Population uniqueness requires assumptions on the underlying distribution.

We repeated the dual check for all 1,000 resamples in the chapter. Theorem `bootstrapWeightedObjective` verifies that combining repeated participants and multiplying their loss weights by their draw counts preserves the objective for every candidate coefficient vector. After refitting the propensity in each resample, all 44,000 weighted quantile fits passed the full-rank and strict dual checks. The smallest normalized dual margin was $7.72\times10^{-7}$, above the numerical threshold of $10^{-8}$. This supports unique fits in these particular resamples. Coverage for the fitted NHEFS procedure remains open. [Reproducible bootstrap check](report/chapter5-bootstrap-fits.Rmd) · [Results](output/chapter5-bootstrap-fits.md).

For the percentile construction, `percentileLowerMiss` and `percentileUpperMiss` relate endpoint errors to opposite tails of the sampling distribution. For example, if the estimated lower bound plus its centered lower bootstrap quantile exceeds the true lower bound, then either the estimation error exceeds a reference cutoff $c$ or the bootstrap quantile exceeds $-c$. The two events may be dependent. In the chapter’s 1,000 draws at sensitivity 1.5, the percentile endpoints were 0.178 and 6.666 kg. Reflecting the opposite bootstrap quantiles about the corresponding point estimates (the basic bootstrap interval) gives −0.008 and 6.880 kg. Its largest positive grid level is 1.4. This comparison shows that the interval construction affects the reported crossing on these data. Establishing which construction attains its intended sampling coverage requires additional distributional assumptions.

### Coverage with 1,000 resamples

In the `msm-nhefs` chunk of `sensitivity-analysis.qmd`, the number of refits stays fixed at 1,000. We let the study size grow and consider one prespecified sensitivity level. For the lower bound, write $T_n=s_n(L-\widehat L)$ and $Y_{nb}=s_n(\widehat L_b^*-\widehat L)$ with $s_n>0$. The first quantity is the reflected estimation error. The second is the centered error in refit $b$. For the upper bound we apply the same argument to $-U$.

Suppose $T_n$ converges in distribution to an atomless law. Given the study, suppose the refits are independent and the conditional law of one $Y_{nb}$ converges in probability to that same law on every continuity set. Then [`BootstrapLaw.ofConditional`](oracle-clt/ProfileInference/BootstrapLaw.lean) gives a joint limit of 1,001 independent draws. Matching the reflected error matters. A symmetric sampling limit and a consistent bootstrap for the usual estimation error suffice. The next section proves these conditions for saturated regressions on a finite table.

Among the 1,001 limiting draws, [`rankProbability`](oracle-clt/ProfileInference/Rank.lean) gives probability $k/1001$ that the reflected error falls below the $k$th sorted refit error. R’s default rule uses position $1+999p$. At $p=0.025$ it assigns weight $1/40$ to draw 25 and $39/40$ to draw 26. At $p=0.975$ the position is 975.025. Each limiting miss probability therefore lies between $25/1001$ and $26/1001$.

Under these conditions [`chapterCoverage`](oracle-clt/ProfileInference/Thousand.lean) gives a lower limit of $949/1001$ (94.805%) for coverage of the entire population interval. The endpoint estimators may be dependent. Using draws 25 and 976 without interpolation, [`outwardCoverage`](oracle-clt/ProfileInference/Thousand.lean) raises the guarantee to $951/1001$ (95.005%). At $\Lambda=1.5$ this changes the saved NHEFS interval from $[0.178,6.666]$ to $[0.168,6.667]$ kg. The largest grid value with a positive lower endpoint remains 1.5.

When both endpoints and their refits coincide, as at $\Lambda=1$, the two misses are disjoint. Theorem `chapterPoint` subtracts both limiting probabilities exactly. In the reference experiment with independent uniform errors on $[-1/2,1/2]$, [`uniformPoint`](oracle-clt/ProfileInference/Uniform.lean) gives interpolated coverage $18981/20020$, or 94.8102%. With standard normal errors, numerical integration gives 94.8104%. These examples isolate the effect of using 1,000 refits. Neither percentage estimates coverage in NHEFS. [R calculation](report/chapter5-percentile-ranks.Rmd) · [Results](output/chapter5-percentile-ranks.md).

### When the conditional limit holds

We can prove the bootstrap assumptions for a saturated version of `qb_upper` in `sensitivity-analysis.qmd`. Participants are independent draws from a common distribution on finitely many rows $(X,A,Y)$. Each profile has positive mass in both arms. We fit one propensity and one quantile per profile. For $\Lambda>1$, assume that in each arm and profile, for both $V=Y$ and $V=-Y$, some cutoff $q$ satisfies

$$
\Pr(V<q\mid A,X)<\frac{\Lambda}{1+\Lambda}<\Pr(V\le q\mid A,X).
$$

We take the quantile level strictly inside a jump in the conditional distribution. We can have several people at the cutoff. At either end of the jump an arbitrarily small frequency change could move the minimizing cutoff.

Write $p$ for the row probabilities and $F(p)$ for one endpoint. In each profile the fitted arm probability is the arm count divided by the profile count. The odds weights are constant within that arm and profile. We minimize the quantile loss over the finite list of outcome values. [`Jump.stable`](oracle-clt/ProfileInference/Regular.lean) shows that the minimum equals the loss at the same cutoff throughout a neighborhood of $p$. Thus the minimized loss is locally linear in the frequencies. Theorem `Regular.numeratorSum` recovers the chapter’s residual numerator. The fitted odds change with the frequencies. Theorem `Regular.denominator` shows that the inverse weights restore each profile’s full mass, so the denominator divided by sample size equals one on every table with overlap.

To see why resampling works, let $\widehat p$ be the observed frequency vector and $\widehat p^*$ the frequencies in one resample. We partition the unit interval into pieces of lengths $\widehat p_i$ and draw independent uniforms. The same uniforms select rows under $p$. As $\widehat p$ approaches $p$, a draw almost surely selects the same row under both partitions. The variance of the difference between paired row scores vanishes. [`Paired.delta`](oracle-clt/ProfileInference/Delta.lean) transfers the Gaussian limit to the refitted statistic. With $D$ the derivative of $F$ at $p$, $R$ a row drawn from $p$ and $e_R$ its indicator vector, [`UniformSeeds.kernelLimit`](oracle-clt/ProfileInference/Refit.lean) gives

$$
\mathcal L\!\left(\sqrt n\{F(\widehat p^*)-F(\widehat p)\}\mid\widehat p\right)
\ \Longrightarrow\ N\!\left(0,\operatorname{Var}(D e_R)\right)
\quad\text{almost surely}.
$$

The reflected sampling error has the same limiting law. [`UniformSeeds.experiment`](oracle-clt/ProfileInference/Repeats.lean) constructs the study and independent resamples on one product space. Each resample supplies both endpoint estimates. With nonzero limiting variances, [`regularCoverage`](oracle-clt/ProfileInference/RegularCoverage.lean) proves the lower limits of $949/1001$ and $951/1001$ above. At $\Lambda=1$ the coefficient on the quantile loss is zero. No quantile margin is needed. Theorem `pointOneLimit` gives exact limiting coverage $951/1001$ for ranks 25 and 976 and the Gaussian tail formula for interpolation.

We checked the calculation in a two-profile population with two outcomes per arm and profile. The earlier example has a nonunique control quantile for $-Y$. Changing the two counts in that cell from 20 and 30 to 25 and 25 puts every target at least 0.10 from either edge of its jump. At $\Lambda=1.5$ the bounds were $[1.3333,1.8958]$. The maximum discrepancy between the table calculation and the fitted R regressions was below $6.46\times10^{-12}$ across the original table and 1,000 resamples. [R check](report/chapter5-regular-bootstrap.Rmd) · [Results](output/chapter5-regular-bootstrap.md).

I use the exact fit when I have both arms in each profile. Otherwise I use the same formulas with division by zero defined to give zero. The probability I have to do this goes to zero.

### Regressions with shared coefficients

We now let the logistic and quantile regressions in `msm_ate_bounds` share coefficients across profiles. Assume independent draws from a fixed finite support, positive probability on every listed row and both treatment arms represented. The logistic design has full column rank and the population score has a finite root. [`uniqueScore` and `Logistic.localFit`](oracle-clt/ProfileInference/Logit.lean) prove that the root is unique and varies smoothly with the frequencies near the population table. For tables without a finite root we set the coefficients to zero. This convention has no effect on the limiting law.

What happens when the fitted odds change? Suppose the weighted loss slopes balance every regression column. Among the rows with zero residual and positive weight, assume we can choose a set spanning the columns whose slopes are strictly inside their allowed intervals. [`Interior.stable`](oracle-clt/ProfileInference/Active.lean) corrects the imbalance from a small weight change using only those rows. Their slopes remain feasible. The same coefficients still minimize the loss. [`residualFormula`](oracle-clt/ProfileInference/Regression.lean) recovers the chapter’s normalized endpoint from that minimum.

For each arm and outcome sign, impose this condition when $\Lambda>1$. With nonzero endpoint variances, [`regressionCoverage`](oracle-clt/ProfileInference/RegressionCoverage.lean) gives limiting coverage of at least $949/1001$ for R’s interpolation and $951/1001$ for ranks 25 and 976. The targets are the population regression values. Both endpoints use the same 1,000 resamples.

To target the profile bounds, assume overlap and a correctly specified logistic propensity. For $\Lambda>1$, assume each of the four linear quantile regressions represents a conditional quantile strictly inside a distribution jump in every profile. [`endpointAgreement`](oracle-clt/ProfileInference/Specification.lean) identifies the regression targets with the profile bounds. Theorem `specifiedCoverage` gives the same coverage guarantees for those bounds. This proof uses the strict conditional margins directly and needs no separate rank condition on the tied quantile rows.

In a three-profile example, $X$ is uniform on $\{-1,0,1\}$, the treatment log odds are $X\log 2$ and $Y=2X+A+\varepsilon$. The independent error has probabilities $1/4,1/2,1/4$ at $-1,0,1$. At $\Lambda=1.5$, fitting an intercept and slope gave the same bounds as the separate profile fits, $[0.7917,1.2083]$. Dropping the quantile slope widened them to $[0.4444,1.5880]$.

### How refitting changes an endpoint

Let $p_i$ denote row mass, $z_i$ the logistic regressors, $A_i$ treatment and $\pi_i$ the fitted treatment probability. Perturb the masses by $t v_i$. Theorem [`Logistic.equations`](oracle-clt/ProfileInference/EndpointDerivative.lean) gives the derivative of the fitted coefficient vector at zero.

$$
\left[\sum_i p_i\pi_i(1-\pi_i)z_i z_i^\top\right]\dot\beta
=\sum_i v_i z_i(A_i-\pi_i).
$$

We solve one information equation for each direction $v$. The change in fitted log odds is $d_i=z_i^\top\dot\beta$ for treatment and its negative for control.

Write $a_i$ for arm membership, $e_i$ for its fitted probability and $o_i=(1-e_i)/e_i$ for its inverse odds. Let $y_i$ be the signed outcome, $q_i$ the fitted quantile, $k_i=(\Lambda-1/\Lambda)\rho_\tau(y_i-q_i)$ the scaled quantile loss and $B$ the normalized arm endpoint. Under the interior slope condition above, [`ArmLaw.derivative`](oracle-clt/ProfileInference/EndpointDerivative.lean) gives

$$
\begin{aligned}
D &= \sum_i p_i a_i/e_i,\\
D\dot B &=\sum_i v_i a_i\left[(y_i-B)/e_i+o_i k_i\right]\\
&\quad -\sum_i p_i a_i o_i(y_i+k_i-B)d_i.
\end{aligned}
$$

Suppose we kept the fitted probabilities and changed just the frequencies. We would get the first sum. If we also fit the model again we have to add the second sum. We allow the denominator to change in both.

For NHEFS at $\Lambda=1.5$, the treated and control denominators were 0.99560 and 0.99976. We checked twelve perturbation directions at two step sizes against centered differences that refit both regressions. The largest absolute discrepancy was below $3\times10^{-9}$. Omitting the second sum raised it to 0.33234. This checks differentiation at the observed table. The derivative assumes exact fits and finite population support. [R calculation](report/chapter5-regression-bootstrap.Rmd) · [Results](output/chapter5-regression-bootstrap.md).

### Bootstrap coverage with numerical fits

How accurately must we fit the regressions? Let $r_i$ denote the frequency of row $i$ in a resample and $\tilde\pi_i$ the fitted probability. We check the average logistic score.

$$
\left\|\sum_i r_i z_i(\tilde\pi_i-A_i)\right\|_\infty\leq \varepsilon_n.
$$

Near the population table, [`Logistic.errorBound`](oracle-clt/ProfileInference/ScoreResidual.lean) bounds the distance to the exact coefficients by a constant times $\varepsilon_n$. The score is injective, so we need no separate assumption that the numerical coefficients are close.

For each arm and outcome sign, use the computed arm probabilities $e_i$ and weights $w_i=r_i a_i(1-e_i)/e_i$. Write $x_i$ for the quantile regressors and $Q(c)=\sum_i w_i\rho_\tau(y_i-x_i^\top c)$. At the returned vector $c$, check that some dual values $d_i$ satisfy

$$
\begin{aligned}
-\tau w_i &\leq d_i\leq (1-\tau)w_i,\\
\left\|\sum_i d_i x_i\right\|_\infty &\leq \varepsilon_n,\\
Q(c)+\sum_i d_i y_i &\leq \varepsilon_n.
\end{aligned}
$$

For any reference vector $b$, [`Certificate.compare`](oracle-clt/ProfileInference/SolverGap.lean) gives $Q(c)-Q(b)\leq (1+\lVert b\rVert_1)\varepsilon_n$. The regularity conditions above give a fixed $b$ that remains optimal for nearby tables and logistic coefficients. The returned quantile coefficients need not be unique. At $\Lambda=1$ we can omit this check.

We treat the solver as a function of the sample size and frequency table. Assign a tolerance of at least one when a check fails. For every sequence of sampling laws approaching the population table, require $\sqrt n\,\varepsilon_n\to 0$ in probability under sampling from those laws. One sufficient rule is to meet a deterministic tolerance such as $1/n$ on all tables near the population for large $n$ ([`Precision.ofLocal`](oracle-clt/ProfileInference/NumericalCoverage.lean)).

Under these conditions [`solverRate`](oracle-clt/ProfileInference/SolverRate.lean) and [`Negligible.transfer`](oracle-clt/ProfileInference/Transfer.lean) give $\sqrt n(\tilde B^*-\hat B^*)\to 0$ in probability. Here $\tilde B^*$ and $\hat B^*$ are the numerical and exact endpoints on the same resample. The percentile interval uses the numerical values from all 1,000 refits. With the finite-support assumptions and positive endpoint variances above, [`numericalCoverage`](oracle-clt/ProfileInference/NumericalCoverage.lean) preserves the limiting coverage lower bounds of $949/1001$ for interpolation and $951/1001$ for ranks 25 and 976. Theorem `numericalSpecifiedCoverage` targets the profile bounds under the stated specification conditions.

### A finite rule for checking and replacing fits

Can we meet these tolerances even when a resample has no finite logistic maximum? We use $\varepsilon=1/n$ for $n\geq 1$. We keep the proposed logistic coefficients if their score passes. Otherwise we start at zero and move against the first score component outside $[-\varepsilon,\varepsilon]$. For row frequencies $r_i$ and regressors $z_i$, set

$$
C=\sum_i r_i\lVert z_i\rVert_2^2,
\qquad t=\frac{\varepsilon}{\varepsilon+2C}.
$$

Each update changes one coefficient by $t$ and decreases the average negative log likelihood by at least $t\varepsilon/2$. [`LogisticSteps.accurate`](oracle-clt/ProfileInference/LogisticSteps.lean) proves that this reaches the required score tolerance even under complete separation. We use the resulting probabilities for both arms and both signs.

For $\Lambda>1$, keep each proposed quantile fit if its supplied dual vector passes the three checks above. Otherwise start with $d=0$. Write $X$ for the quantile design with rows $x_i^\top$. Set

$$
H=\sum_i w_i|y_i|,\qquad M=\frac{H+1}{\varepsilon^2},
\qquad V(d)=H+d^\top y+M\lVert X^\top d\rVert_2^2.
$$

At each step use $c=-2M X^\top d$. If the gap $Q(c)+d^\top y$ exceeds $\varepsilon$, move $d$ toward the upper end of its allowed interval wherever $x_i^\top c>y_i$ and toward the lower end elsewhere. We move the same fraction $t$ in every row, using the formula above with $C=M\sum_j(\sum_i |x_{ij}|w_i)^2$.

[`DualSteps.costUpper`](oracle-clt/ProfileInference/DualSteps.lean) proves that each update reduces $V$ by at least $t\varepsilon/2$. The dual intervals imply $H+d^\top y\geq0$. Since $V$ starts at $H$, every column imbalance stays below $\varepsilon$ in absolute value. [`DualSteps.certified`](oracle-clt/ProfileInference/DualCertificate.lean) proves all three checks at termination. If the initial cost is $V_0$, [`Descent.finite`](oracle-clt/ProfileInference/Descent.lean) bounds the updates by $1+\lfloor 2V_0/(t\varepsilon)\rfloor$.

[`Proposal.accurate`](oracle-clt/ProfileInference/RefitRule.lean) applies to every nonnegative frequency table with binary treatment and $\Lambda\geq1$. The starting proposals may even be zero. Under the population assumptions above, `Proposal.coverage` and `Proposal.specifiedCoverage` give the respective coverage guarantees without a rate assumption on the proposals. The proof uses real arithmetic and a deterministic rule on frequency tables. It does not verify floating-point implementations of `glm.fit` or `rq.wfit`.

The stopping bound can be large. At $n=80$, a perfectly separating binary regressor took 1,403 updates. In a second example, the outcomes $0,1,1,3$ had equal mass and both design columns were constant. At $\tau=0.6$ the dual rule took 15,964,135 updates and returned a fitted quantile of 1.000006. The exact quantile is one. [R calculation](report/chapter5-finite-updates.Rmd) · [Results](output/chapter5-finite-updates.md).

We checked the original NHEFS sample and all 1,000 resamples at eleven sensitivity levels. At $n=1{,}566$, the tolerance is $0.000639$. The largest absolute average logistic score was $1.46\times10^{-7}$. All 44,000 resampled quantile fits passed with reconstructed dual values. The largest column residual and absolute gap were below $6\times10^{-15}$. No replacement was needed. The replay reproduced the saved endpoints within $6\times10^{-15}$ kg. At $\Lambda=1.5$, tightening the logistic deviance tolerance changed no endpoint by more than $2.64\times10^{-8}$ kg. These observations concern one sample size. [R calculation](report/chapter5-solver-accuracy.Rmd) · [Results](output/chapter5-solver-accuracy.md).

### Finite samples and quantile ties

Theorem `rareOutcomeBootstrapMiss` shows why the percentile rule alone cannot guarantee 95% coverage in finite samples. Consider a randomized study with 100 treated subjects, independent binary treated outcomes of mean 0.01, and identically zero control outcomes. At sensitivity level one the arm-mean contrast targets 0.01. The chance that every treated outcome is zero is $0.99^{100}=0.366032$. On that event every empirical resample within the treated arm gives mean zero, so even the largest resampled mean falls below the target. Coverage of the percentile interval is therefore at most 63.40% in this design, regardless of the number of resamples. This example concerns a rare binary outcome; coverage for the chapter’s NHEFS weight-change estimator is still open.

We evaluated percentile coverage in two binary populations with exact sensitivity bounds. Theorem `binaryQuantileMinimum` proves that the minimum binary quantile loss is the smaller of its values at zero and one. Together with `quantileBoundLossIdentity`, this gives both arm bounds directly from the four cell counts. At sensitivity 1.5 we drew 2,000 independent datasets of 1,566 people per design and used 1,000 bootstrap resamples per dataset. With treated success probability 0.30, the percentile interval contained the entire population identified interval in 93.80% of datasets (Monte Carlo SE 0.54 percentage points). At treated success probability 0.40, where the upper-bound quantile is nonunique, coverage was 93.55% (SE 0.55 points). These are finite-sample results for the specified binary laws. [Simulation and target formulas](report/chapter5-coverage.Rmd) · [Results](output/chapter5-coverage.md).

Why can inference change at a quantile tie? Theorem `binaryEndpointAtTie` gives the exact change in the upper arm bound when the success probability moves away from $1/(1+\Lambda)$. With arm probability 0.30 and sensitivity 1.5, a one-percentage-point decrease from 0.40 lowers the bound by 1.35 percentage points. An equal increase raises it by only 0.767 points. For 470 independent treated observations with the other inputs fixed, summing the binomial probabilities gives a downward sampling bias of 0.526 percentage points. The ordinary bootstrap estimates a mean downward bias of 0.218 points in that design. The calculation isolates the upper arm endpoint.

Theorem `binaryTieMeanBias` gives the exact bias for any finite sampling distribution of an unbiased success fraction at this tie. Its magnitude equals the mean absolute error of the fraction times half the difference between the two slopes, $(1-e)(\Lambda-1/\Lambda)/2$. With the preceding parameters this multiplier is 0.291667. The exact downward biases at 47, 470 and 4,700 treated observations are 1.665, 0.526 and 0.166 percentage points. The result holds with the arm probability fixed.

The chapter also estimates the arm probability. Conditional on its observed share, `binaryTieConditionalBias` splits the bias into the change from using that share in the population endpoint and the bias from estimating the success fraction within the arm. For 1,566 independent participants with quitting probability 0.30, enumerating all nonempty treatment and control counts and all possible treated success counts gives a downward bias of 0.52653 percentage points. The corresponding fixed-count calculation at 470 treated participants gave 0.52558 points. Both calculations concern the treated upper endpoint in the binary design.

For Monte Carlo precision, `selectedBootstrapSignError` bounds the chance of an incorrect decisive comparison after inspecting the grid by the sum of the pointwise error probabilities. Applying exact binomial intervals with a Bonferroni correction to the 1,000 saved draws gives 0.0045 to 0.0254 for the probability of a nonpositive resampled lower bound at sensitivity 1.5. This straddles the percentile cutoff 0.025. The ideal-bootstrap positive grid threshold can be localized to 1.4 or 1.5 at simultaneous 95% Monte Carlo confidence conditional on these data. Coverage for the underlying population bound remains a separate question.

For the paragraph on Lee bounds, `leeTrimmedRange` proves the finite-support trimming step. Under randomized treatment and selection that can only increase with treatment, selected controls are always-selected units. In the selected treatment arm, their share is the control selection rate divided by the treatment selection rate. Keep that fraction of observations, starting from the lowest or highest outcomes, and subtract the selected-control mean. The two endpoints bound the effect among always-selected units, and every intermediate value is attainable by an allocation of always-selected status. Ties can be retained fractionally. For example, suppose selected treated outcomes are 0, 2 and 8 with probabilities 0.25, 0.50 and 0.25. If the retained share is 0.60 and the selected-control mean is 1, both endpoints retain 0.35 probability mass at outcome 2. Retaining the low tail gives an effect of 1/6 and retaining the high tail gives 3.5. This example illustrates the trimming calculation under its selection assumptions.

Theorem `leeSelectionWeights` links the retained fraction to the target population. Group treated outcomes by value and split each cell into people who would always be observed and people observed only if treated. The correct retention weight is the always-observed share within that cell. Averaging these weights over selected treated outcomes gives the overall always-observed fraction among them. Weighting the outcomes and dividing by that fraction recovers the always-observed group’s treated mean exactly. The proof allows empty outcome cells and requires a positive always-observed population.

## Chapter 6. Estimation

Chapter 6 asks what happens when we omit treatment interactions. Theorem `commonSlopeStrata` verifies that with a separate intercept in each stratum and positive total within-stratum treatment variation, the common regression slope weights each stratum contrast by its mass times its treatment variance. Under constant treatment probability these weights recover the population stratum shares, even with heterogeneous effects and unequal treatment-group sizes. In the 401(k) data the additive linear regression gives a participation coefficient of 12,105 dollars, compared with 14,160 dollars for the participant-standardized interacted regression. Those specifications use continuous covariates and linear predictors.

For those continuous covariates, `residualWeightedContrast` gives the exact sample identity. Residualize participation against the additive features. Orthogonality to the baseline fitted assets and to the fully interacted model residuals leaves a signed weighted average of the fitted contrasts among participants. Relative to equal participant weights, the income component changes the estimate by −1,875.77 dollars and the age component by −179.30 dollars. The sum reproduces the difference between the two fitted coefficients.

Equation 10 divides the odds-weighted control total by the number of participants. Theorem `attOutcomeShift` shows how that choice affects the sample estimate when we add a constant to every outcome. With the chapter’s income-and-age logistic fit, the control weights sum to 2,827.76 for 2,594 participants. Adding 10,000 dollars to every household’s assets lowers the equation 10 estimate by 901.15 dollars. Dividing the control total by its own weight sum instead makes the common shift cancel. These calculations describe the finite-sample weighting formulas.

One nonparticipating household with net assets of 1,324,445 dollars received 2.32% of the normalized control weight. Its contribution accounted for 2,770 dollars of the 6,600-dollar gap between the two ATT formulas on the original asset scale. Theorem `attControlRefit` separates two changes when we delete a control and recompute the normalized ATT. Dropping this household and renormalizing the original odds raised the ATT by 29,726.64 dollars. Refitting the participation model reduced that increase by 647.76 dollars. The net increase was 29,078.89 dollars. This deletion measures sensitivity to one household.

For the 401(k) participant contrast, `controlDeletionNormal` verifies how deleting one control changes the least-squares normal equations. With full rank after deletion, the change in the fitted participant contrast equals the deleted residual times the prediction weight at the participant mean, divided by one minus the control’s leverage. Deleting a participant changes the averaging population. Across the 9,915 households, the largest absolute change was \$1,245 for a control and \$565 for a participant. Direct refits reproduced both. The delete-one jackknife standard error was \$2,732, close to the household bootstrap result of \$2,671. [Household deletion calculation](output/chapter6-att-deletions.md).

How much less do the babies weigh on average if their mothers smoke during pregnancy? With the adjustment in the R example we get 234 g less. The standard error is 23 g. Our 95% interval goes from −279 to −188 g. We need consistency, conditional exchangeability and overlap to interpret this causally.

For the birthweight IPWRA estimate, `ipwraResidualSlope` differentiates the inverse logistic arm probability times the outcome residual as both fitted models change. We used this derivative in the weighted normal equations for smokers and nonsmokers and included the change in the covariate distribution used to average predictions. At the estimate of −233.18 g, the resulting analytic standard error was 24.89 g. The chapter’s 999 birth-record resamples gave 24.2 g. Centered differences from individual-record reweighting and full refitting agreed with the analytic influence values to within 0.00005 g on the checked records, including the largest absolute influence value. [Calculation and results](output/chapter6-ipwra-inference.md).

Why do the two adjusted birthweight estimates differ by only 0.595 g? Theorem `augmentedFitDifference` pairs each change in a linear outcome coefficient with the imbalance in that feature under the arm’s inverse weights. Weighted least squares makes the arm’s weighted residual total zero, so the identity applies directly to IPWRA minus AIPW. With the chapter’s original coding, maternal age contributes +1.216 g and the intercept −0.851 g. The remaining three terms contribute +0.230 g together. The sum reproduces the difference between −233.179 g and −233.774 g. The individual contributions depend on the feature coding.

The birthweight code uses the fitted probabilities directly. In the 4,642 records they ranged from 0.05686 to 0.72361. Theorem `sampleIPWBalanceGap` explains why a fitted logistic score near zero can coexist with residual covariate imbalance. For each participant, the contribution to the unnormalized weighted difference for a feature $X$ is $X(A-p)/[p(1-p)]$. The logistic score equation sums $X(A-p)$. In the chapter fit, the mean logistic score for maternal age was $-1.24\times 10^{-8}$. Normalizing the inverse weights separately in each arm gave mean maternal ages of 26.04 years among smokers and 26.47 years among nonsmokers.

Theorem `armScoreStability` bounds the change in one arm’s AIPW score when the outcome and propensity predictions change. The outcome prediction error is multiplied by the absolute value of one minus the observed inverse-probability weight. The propensity error is multiplied by the absolute outcome residual and divided by the square of the overlap bound. This holds observation by observation, including for same-sample fits. It identifies which prediction errors must be controlled to use the score standard-deviation bound above.

Theorem `contrastSEStability` propagates the two arm errors to the reported standard error. Add the treated and control error bounds within each person, square those sums, add them across people, and divide by $n(n-1)$. The square root bounds the absolute difference between the fitted and reference standard errors. This calculation retains the pairing of the two scores and permits both models to use the same sample.

Theorem `waldCoverageRareZero` relaxes the positivity requirement in the Wald coverage proof. A sample standard error can be zero in some finite samples. If the probability of a nonpositive standard error tends to zero and the studentized estimation error converges to a standard normal distribution, the interval still attains its Gaussian limiting coverage. The probability discrepancy caused by the exceptional samples is bounded by their probability. Theorem `waldCoverageConsistentScale` derives this condition when the reported standard error multiplied by the square root of sample size converges in probability to a positive constant. Every nonpositive standard error then gives a scaled error at least that constant away from its limit.

For the AIPW interval based on equations 11–12, [`birthweightApproxCoverage`](oracle-clt/ProfileInference.lean) gives the standard error and studentized limits from [Chapter 4](#chapter-4.-applied-graph-workflow-for-smoking-cessation) with raw logistic probabilities. We use the same sampling, moment, positive variance and numerical accuracy assumptions. Each of a fixed finite set of profiles has positive probability in both arms. The limiting coverage is $P(-1.96\leq Z\leq 1.96)$ for a standard normal $Z$.

We define profiles by the union of the five covariates. Correct specification requires that education add nothing to mean birthweight given smoking and the other covariates, and that prenatal care add nothing to the smoking probability given the other covariates. In the [R check](output/profile-score-equations.md), 284 of the 916 observed profiles included both smokers and nonsmokers. The largest absolute mean equation was $1.24\times10^{-8}$, below $1/\sqrt{4642}\approx0.01468$. Tightening the logistic convergence tolerance changed the estimate and standard error by less than $0.000001$ g each. A small numerical discrepancy cannot establish correct specification.

Theorem `mainEffectsMisspecification` gives a population example where the chapter’s main-effect fitting equations hold exactly and the adjusted estimate is biased. Two independent fair binary covariates define four profiles. Both potential outcomes equal one when the covariates differ and zero when they agree, so the true effect is zero. Treatment probability is 0.75 when the covariates differ and 0.25 otherwise. Omitting the interaction gives a fitted treatment probability of 0.5 and fitted arm means of 0.75 and 0.25. Lean verifies every intercept and slope score equation and an augmented contrast of 0.5. Fitting the regressions in R with the eight population cell masses reproduced that contrast. This illustrates why the birthweight data alone cannot establish correct specification.

### AIPW inference with one correct model

In `estimation.qmd`, the `aipw1` chunk reports the sample standard deviation of the augmented contrasts divided by $\sqrt n$. What changes if only one model is correct? We still recover the standardized mean contrast. Estimating the coefficients of the correctly specified model can now affect the standard error.

We assume independent draws from a fixed finite set of records with positive masses $p_i$. Both arms have positive probability at every profile of the five covariates. The logistic design has full column rank and a finite population score root. Both arm Gram matrices are invertible. We use exact fits and positive limiting variances. [The identification proof](oracle-clt/ProfileInference/AugmentedTarget.lean) requires either the correct smoking probabilities or both correct conditional means given the common profile. A causal interpretation also requires consistency and conditional exchangeability.

Let $x_i$ and $z_i$ be the outcome and logistic regressors. Write $A_i$ for smoking, $\pi_i$ for its fitted probability and $e_{ai}$ for the fitted probability of arm $a$. Let $m_{ai}$ be the prediction from ordinary least squares in arm $a$. Define

$$
\begin{aligned}
D_{ai}&=\mathbf 1\{A_i=a\},&
r_{ai}&=Y_i-m_{ai},&
u_{ai}&=D_{ai}r_{ai}/e_{ai},\\
\tau_i&=m_{1i}+u_{1i}-m_{0i}-u_{0i},&
T&=\sum_i p_i\tau_i.
\end{aligned}
$$

The chapter averages $\tau_i$. To account for [refitting the outcome equations](oracle-clt/ProfileInference/AugmentedFit.lean), we pair the residual with the imbalance in the outcome regressors.

$$
\begin{aligned}
G_a&=\sum_j p_jD_{aj}x_j x_j^\top, &
b_a&=\sum_j p_j(1-D_{aj}/e_{aj})x_j,\\
c_{ai}&=D_{ai} r_{ai} x_i^\top G_a^{-1} b_a.
\end{aligned}
$$

For the smoking model let $H=\sum_j p_j\pi_j(1-\pi_j)z_jz_j^\top$. [The full derivative](oracle-clt/ProfileInference/AugmentedInfluence.lean) for a small increase in the mass on record $i$ is

$$
\begin{aligned}
g&=\sum_j p_jz_j\{(1-\pi_j)u_{1j}+\pi_j u_{0j}\},\\
\psi_i&=\tau_i-T+c_{1i}-c_{0i}-(A_i-\pi_i)z_i^\top H^{-1}g.
\end{aligned}
$$

Correct probabilities give $b_a=0$ by covariate balance. Correct means give $g=0$ by conditional mean zero of the residuals. When both hold, [`birthweightRawWald`](oracle-clt/ProfileInference/AIPW.lean) justifies the chapter’s interval. When either holds, `AIPW.birthweightInference` justifies using the sample standard deviation of the fitted $\psi_i$ divided by $\sqrt n$. It also proves conditional bootstrap consistency and covers the 999-refit percentile rules below.

Let $W=\sum_i p_i(\tau_i-T)^2$ and $V=\sum_i p_i\psi_i^2$. Theorem [`birthweightRawCoverage`](oracle-clt/ProfileInference/AIPW.lean) applies the [working variance calculation](oracle-clt/ProfileInference/WorkingVariance.lean) to the chapter’s interval. For a standard normal $Z$, its limiting coverage is

$$
P\!\left(|Z|\leq 1.96\sqrt{W/V}\right).
$$

We enumerated three populations with three equally likely covariate profiles, binary treatment and independent two-point outcome noise. We varied the treatment probabilities and the curvature of the treated mean. The chapter’s limiting coverage was 95.00% with both models correct, 95.88% with only the propensity correct and 94.26% with only the means correct. Direct refits reproduced the derivative within $10^{-9}$ across all 36 perturbations.

For the 4,642 births, the estimate was $-233.77$ g. Accounting for both fits raised the standard error from 23.30 to 24.56 g and gave an interval of $[-281.92,-185.63]$ g. The largest derivative discrepancy among 21 checked records was below $0.000002$ g. On the same 999 resamples as the IPWRA example, refitting AIPW gave a bootstrap standard error of 23.99 g and an interpolated percentile interval of $[-282.09,-188.66]$ g. These data do not establish either specification or finite-sample coverage. [R calculation](report/chapter6-aipw-inference.Rmd) · [Results](output/chapter6-aipw-inference.md).

### Regression adjustment and weighting

[Lean source](CausalEconometricsLean/RegressionAdjustment.lean). Suppose we want the average fitted difference for participants in the 401(k) example. We can predict twice for each person, subtract and average. With linear adjustment we can also do this once at the mean covariates of the participants. See averageContrast. So if we subtract the treated means from the covariates we can just read off the treatment coefficient. This works for any number of covariates and any target group if we use its means. In IPWRA can we fit a single regression for the two arms? Yes, if we include all the interactions. In interactedMinimizers we show that minimizing the sum of the two losses with common baseline coefficients and full interactions gives exactly the separate minimizers even when these are not unique. For a causal interpretation we still need the assumptions in the chapter.

In equation 7 suppose we look at just the people who received treatment. Can we get back the original proportions of every baseline group by weighting? Use the reciprocal of the true propensity. In weightedArmBalance we get the population probability of each group. We can do this for either arm with positive probabilities and an integrable weighted arm indicator. We haven’t used any assumption on the potential outcomes yet. To get the mean potential outcome by weighting the observed outcome in an arm, [Population weighting](CausalEconometricsLean/PopulationWeighting.lean) uses the conditional moment implied by consistency and conditional mean exchangeability. We need the propensity positive almost surely, the inverse weights measurable and the outcomes and weighted outcomes integrable. We work with a general covariate sigma-algebra so we can have continuous covariates too.

For the effect among participants, `targetArmBalance` proves that weighting nonparticipants by the true participation odds reproduces the participant mass in every baseline subgroup. Normalizing by the overall participant share therefore gives the participant covariate distribution. The overlap requirement is one-sided: every profile with positive participation probability must have positive nonparticipation probability, almost surely. Profiles found only among nonparticipants receive zero target mass. The theorem concerns covariate balance; interpreting an outcome difference as a treatment effect still requires the outcome identification assumptions.

### Why the IPWRA point estimates agree

For birth weight the regression adjustment with inverse weights gives −233.179 g. Now take the two sets of predictions from this IPWRA fit. For each arm multiply each residual by the same weight we used in fitting the regression for that arm. Add them up. We included a constant so we have just calculated the left side of the normal equation for the constant. We get zero. See weightedIntercept. This explains why I got −233.179 g again with AIPW. In ipwraScoreTotal we get exactly the same point estimate. In R the absolute value of the average correction was less than 0.000000001 g.

How much bias do we have in the standardized mean in one arm? With finitely many strata we can solve the weighted intercept equation for the bias in the population. In ipwraPopulationBias we get zero if we get either the probability of being in the arm or the mean in that arm right. This gives us double robustness. Now draw a sample. Suppose the stratum frequencies and arm outcome totals approach their population values and both fits converge. We need positive limiting probabilities, the weighted intercept equation to hold eventually and one of the two limits to be right. Then we get convergence of the standardized mean in ipwraStandardizationLimit.

We have finitely many strata. Suppose the arm frequencies, outcome totals by arm and fitted propensities converge with positive limiting propensities. Then the moments we need for weighted least squares also converge. With full column rank in the limiting weighted design we get convergence of the predictions at any fixed values of the regressors. See weightedPredictionLimit.

### IPWRA inference with one correct model

The `ipwra-bootstrap` chunk in `estimation.qmd` refits the smoking probabilities, refits both weighted birthweight regressions and averages over the resampled records. Each step contributes to sampling uncertainty.

Say we draw independently from a fixed finite list of records. Each has positive probability and we have both arms at each profile in the population. We need full column rank in the logistic design and a finite root of the population score equations. We include an intercept in the outcome regression and assume we can invert the weighted Gram matrix in each arm. We need a positive limiting variance. We solve exactly. What if we can’t find a root because none exists, or we get a singular system? We put in zeros for the coefficients. The probability we need this convention goes to zero.

[`Model.identify`](oracle-clt/ProfileInference/DoubleRobust.lean) shows that the population fit equals the standardized conditional mean contrast if either the propensity model is correct or both arm means are linear in the outcome regressors. With correct probabilities, the weighted intercept equation recovers each population mean. With correct means, the weighted normal equations recover the outcome coefficients. Interpreting this contrast as an ATE also requires consistency and conditional exchangeability.

Let $p_i$ be the mass of record $i$, $A_i$ its treatment and $\pi_i$ its fitted treatment probability. Write $x_i$ and $z_i$ for the outcome and logistic regressors. In arm $a$, let $e_{ai}$ denote its fitted probability and $m_{ai}$ its fitted outcome. Define

$$
\begin{aligned}
w_{ai}&=\frac{\mathbf 1\{A_i=a\}}{e_{ai}},&
G_a&=\sum_i p_i w_{ai}x_i x_i^\top,\\
h_{ai}&=x_i^\top G_a^{-1}\sum_j p_jx_j,&
c_{ai}&=h_{ai}w_{ai}(Y_i-m_{ai}).
\end{aligned}
$$

The term $c_{ai}$ accounts for refitting the weighted outcome regression at fixed propensities. The factor $h_{ai}$ converts a change in a regression equation into a change in the standardized prediction. [`Arm.dFit` and `Arm.dMean`](oracle-clt/ProfileInference/WeightedDerivative.lean) also account for the change in the weights. For the logistic fit write

$$
\begin{aligned}
H&=\sum_i p_i\pi_i(1-\pi_i)z_i z_i^\top,\\
g&=\sum_i p_i z_i\{(1-\pi_i)c_{1i}+\pi_i c_{0i}\}.
\end{aligned}
$$

Let $T(p)$ denote the fitted effect. [`Model.contamination`](oracle-clt/ProfileInference/IPWRAInfluence.lean) differentiates $T((1-t)p+t\delta_i)$ at zero, where $\delta_i$ puts all mass on record $i$. The derivative is the influence value

$$
\psi_i=m_{1i}-m_{0i}-T(p)+c_{1i}-c_{0i}
-(A_i-\pi_i)z_i^\top H^{-1}g.
$$

The first three terms change the averaging population. The last term refits the smoking model. The influence values average to zero under $p$. For inference we substitute the empirical frequencies and use the sample standard deviation of the resulting values divided by $\sqrt n$.

[`birthweightInference`](oracle-clt/ProfileInference/IPWRA.lean) gives a Gaussian limit with variance $\sum_i p_i\psi_i^2$ for the estimation error multiplied by $\sqrt n$. It proves consistency of the [estimated variance](oracle-clt/ProfileInference/TableVariance.lean), the standard normal limit after studentization and coverage of the Wald interval with critical value 1.96. The conditional law of the centered, scaled bootstrap refit converges to the same Gaussian law.

### Percentiles with 999 birthweight refits

R uses positions 25.95 and 974.05, counting from one. [`point999`](oracle-clt/ProfileInference/NineNinetyNine.lean) gives limiting coverage between 94.8% and 95% for these interpolated percentiles. Using ranks 25 and 975 gives exactly 95% in the limit. The 999 draws stay fixed in number as the study grows. Numerical integration gives 94.8103% for interpolation in the Gaussian reference experiment.

We replayed the chapter’s 999 resamples. The bootstrap standard error was 24.25 g. The interpolated interval was $[-282.76,-187.50]$ g. Ranks 25 and 975 gave $[-282.76,-187.27]$ g. These calculations do not establish finite-sample coverage or correct specification for the birth records.

We also checked two three-profile populations with only one correct model. When the propensity was correct, the standard deviation of the full influence value was 2.726, compared with 2.744 for the augmented score treating the fits as fixed. When the outcome means were correct, the corresponding values were 2.281 and 2.207. Both point estimates recovered the target. Across all 24 record perturbations, direct refitting agreed with the analytic derivative within $2\times10^{-9}$. [Population designs and R calculations](report/chapter6-ipwra-bootstrap.Rmd) · [Results](output/chapter6-ipwra-bootstrap.md).

### Numerical fits for AIPW and IPWRA

How accurately must we solve the three regressions in `aipw1` and `ipwra-bootstrap`? We keep the finite record space, overlap, rank, finite logistic root and positive limiting variance assumptions above. Either the smoking probabilities or both arm means must be correct given the common covariate profile. IPWRA also uses an intercept in the outcome model.

Let $q$ be the record frequencies and $c$ the three coefficient vectors. Write $s(q,c)$ for the stacked mean equations. The first block is the logistic score with sign chosen as fitted minus observed. The next two blocks use the same sign for the outcome residuals, with weights $D_{ai}$ for AIPW and $D_{ai}/e_{ai}$ for IPWRA. We divide each sum by the full sample size. Write $T(q,c)$ for the reported contrast and $T_0(q)$ for its exact fit.

[`Regular.bound`](oracle-clt/ProfileInference/StackedRate.lean) proves that for frequencies near the population law and sufficiently small residuals,

$$
|T(q,c)-T_0(q)|\leq C\,\|s(q,c)\|_\infty.
$$

The [shifted equations](oracle-clt/ProfileInference/StackedFit.lean) recover the proposed coefficients from the frequencies and residuals. We need no separate assumption that the proposed coefficients are close to a particular root. A sufficient condition is that $\sqrt n\,\|s(q,c)\|_\infty$ converge to zero in probability along every sequence of sampling laws approaching the population law.

We compute the standard error at the returned coefficients. Let $d_i$ put unit mass on record $i$. [`Regular.jacobian`](oracle-clt/ProfileInference/StackedJacobian.lean) proves local invertibility and justifies the linear solve

$$
\begin{aligned}
s_c b_i&=-s_q(d_i-q),\\
\psi_i&=T_q(d_i-q)+T_c b_i.
\end{aligned}
$$

Subscripts denote partial derivatives at $(q,c)$. We hold the residuals fixed as we change frequencies. The first line gives the change in the three coefficient vectors. The second includes the direct effect of changing the averaging distribution. Our estimated variance for the scaled effect is $\sum_i q_i\psi_i^2$. Dividing by $n-1$ and taking the square root gives the standard error.

[`checkedAIPW` and `checkedIPWRA`](oracle-clt/ProfileInference/StackedBirthweight.lean) accept any proposed coefficients when every absolute mean equation residual is at most $1/n$. If the proposal fails, the [rule](oracle-clt/ProfileInference/StackedCoverage.lean) runs finite logistic descent and solves the two linear systems. The fallback uses exact real arithmetic. Its arm systems are invertible with probability tending to one. The [inference proof](oracle-clt/ProfileInference/NumericalWald.lean) gives the sampling limit, Wald coverage and the two 999-refit percentile limits. The conditional bootstrap law centers on the numerical study estimate. All these results allow one misspecified model.

We checked the original 4,642 births and all 999 resamples for each estimator. We used separate arm regressions for the fully interacted AIPW fit. Every default fit passed. The largest absolute mean residual was $8.69\times10^{-8}$, compared with $1/n=0.0002154$. Tightening the logistic tolerance changed the estimates by at most $0.0000015$ g. This check cannot establish a convergence rate for R’s default solver.

We also set each equation residual to $1/(2n)$ or $-1/(2n)$. With these offsets the AIPW estimate moved by $-0.071$ g and IPWRA by $-0.051$ g. Solving the 15 equations jointly and computing the derivative by arm agreed within $2\times10^{-9}$ g. Direct perturbations of 21 records per method agreed within $0.00008$ g. [R calculation](report/chapter6-numerical-fits.Rmd) · [Results](output/chapter6-numerical-fits.md).

### Fitting the smoking probabilities

If I give you two logistic regressions with the same features and different coefficients can both solve the population score equations? Yes, if I have collinearity. Can I get two different propensities this way? No. With finitely many strata of positive probability we get the very same linear predictor in each stratum. See propensityScoreUnique. In propensityScoreLimit we take any sequence or subsequence along which the coefficients have a finite limit. Let the stratum and treated stratum frequencies converge to their population values and let the sample scores go to zero. Under correct specification we get the true probabilities from the limiting coefficients.

What keeps the fitted log odds from going to infinity? Cross-tabulate treatment and stratum. Take the smallest cell count and divide by the full sample size. Suppose we get a positive number. Divide log(2) by this number. In logisticPredictorBound we show that the absolute fitted log odds in every stratum must be at most this large if we do at least as well as setting every coefficient to zero. What if we have an empty cell? We have only finitely many strata of positive mass and both arms occur in each in the population. Once the stratum and treated stratum frequencies get close enough to their population values we can use half the smallest population cell share as a lower bound on all the sample shares. We get this bound eventually by convergence of the frequencies in eventualArmOverlap. The theorem predictorScoreLimit shows that every convergent subsequence of fitted log odds has the true log odds as its limit under correct specification and vanishing sample scores. This conclusion allows redundant features because it requires no convergence of individual coefficients. The theorem boundedPropensityConsistency combines the eventual bound and uniqueness of subsequential limits to prove that the full sequence of fitted probabilities converges to the true probability in every stratum. This is a pathwise result conditional on the stated frequency and score limits.

Theorem `propensityPredictorRate` gives a finite-sample error bound for an exact logistic score solution. In each observed profile let h be its sample share and r its treated share of the full sample minus h times its true propensity. If the true log odds are linear in the features and the logistic slope between true and fitted log odds is at least k > 0 in every profile, the sample mean squared log-odds error is at most the sum of r²/h across profiles divided by k². This bound allows redundant features. Theorem `logisticSecantBound` supplies a positive k whenever the absolute true and fitted log odds are bounded by a common L. One valid choice is exp(−L) divided by (1 + exp(L))².

Theorem `approximatePropensityRate` retains the numerical score residual. The additional term on the squared-error bound before division by k² is twice k times the inner product of the coefficient error and the vector of average score residuals (fitted minus observed). In the 4,642 birthweight records, R’s logistic fit converged in four iterations. The largest absolute average score residual was 1.24 × 10⁻⁸, for maternal age in years. The coefficient error relative to the population remains unknown.

### Predicting birthweight in each group

For the interacted birthweight regression, `outcomePredictionRate` bounds the squared prediction error within each observed arm. Suppose the true arm mean is linear in the four outcome features and the fit solves the least-squares normal equations. In each observed arm-by-profile cell, let h be its share of the full sample and let r be its total outcome residual at the true mean divided by full sample size. The sum of squared prediction errors weighted by h is at most the sum of r²/h.

Theorem `profilePredictionTail` gives the sampling implication. With K fixed profiles, let the good event be that every empirical profile share is at least c > 0 and the fitting inequality holds. The probability that n times the weighted squared prediction error exceeds K M²/c is at most the probability of leaving that event plus the sum of the probabilities that the absolute root-n-scaled residual shares exceed M. Thus if the good event has probability approaching one and each scaled residual share is bounded in probability, n times the weighted squared error is bounded in probability. Theorem `profileCountFloorTail` verifies the frequency condition under sampling. If every one of K prespecified cells has expected sample share at least 2c, cell indicators are pairwise independent across subjects, and each indicator has variance at most V, the probability that any cell has sample share below c is at most K V/(n c²). For fixed K, c > 0, and V, this probability tends to zero. The population lower bound concerns the prespecified cells, including those that might be absent in a given sample.

For a target profile absent from that arm, `targetPredictionBound` applies when its design row is a linear combination of observed arm rows. Its squared prediction error is at most the sum of squared combination weights times the sum of squared prediction errors on the observed arm rows. This uses the same linear outcome model at the target profile. In the birthweight data, we reconstructed all 207 distinct target rows from each arm separately, with a maximum absolute discrepancy below 7 × 10⁻¹³. Using least-norm weights and dividing the arm error sum by the full sample size, the largest corresponding multipliers were 34.73 for nonsmokers and 131.58 for smokers (rounded upward). With the chapter’s data, the five-column design had rank five in each arm. There were 203 outcome profiles among 3,778 nonsmokers and 152 among 864 smokers. Across the five normal equations in each arm, the largest absolute residual score divided by full sample size was 2.29 × 10⁻¹² for nonsmokers and 9.20 × 10⁻¹³ for smokers.

### Coverage of the birthweight interval

For the birthweight AIPW confidence interval, `waldCoverageEvent` verifies that, with positive estimated standard error, the interval covers the ATE exactly when the studentized estimation error falls between −1.96 and 1.96. Theorem `fittedCoverageBracket` compares fitted coverage to the probability that the oracle statistic lies inside a narrower or wider interval. Express both estimation errors in units of the true standard error. Let F be the probability that the fitted and oracle statistics differ by more than a or that the estimated-to-true standard error ratio differs from one by more than b. At critical value z the lower bound is the oracle probability inside radius z(1 − b) − a, minus F. The upper bound is the oracle probability inside radius z(1 + b) + a, plus F. Both comparisons hold in finite samples even when the numerator and standard error use the same observations.

Theorem `waldCoverageLimit` applies weak convergence to that closed interval. If the studentized error converges to a standard normal law, the limiting coverage is 0.9500042 using the chapter’s rounded critical value.

### How fitting affects the treatment-effect estimate

Theorem `aipwScoreExpansion` decomposes the fitted-minus-oracle AIPW score in each arm, observation by observation. With fixed working functions, two terms have conditional mean zero and the third is the product of the propensity and outcome errors divided by the fitted arm probability. Theorem `aipwProductRate` shows that under a bound on this bias from overlap, it vanishes on the root-n scale if the product of the two uniform errors is smaller in order than one over the square root of n. Theorem `aipwProfileProductLimit` treats the corresponding random product across a fixed finite set of profiles. Suppose each empirical share divided by its fitted arm probability stays uniformly bounded. If one fitting error multiplied by √n is bounded in probability in each profile and the other tends to zero in probability there, the aggregate product term multiplied by √n tends to zero in probability. This allows both fits to use the same data.

Theorem `aipwProfileExpansion` groups the exact same-sample difference within each covariate profile. Beyond the product term, it contains the difference between expected and observed arm counts times the outcome-fit error divided by fitted propensity, and the sum of arm outcome residuals times the inverse-propensity error. In the 4,642 birthweight records the five covariates used across the two regressions form 916 observed profiles. Of these, 632 contain only one treatment arm and 392 contain a single record. Thus the chapter’s regressions pool information across profiles. The identity applies to their predictions, including in sparsely observed profiles.

Theorem `sameSampleProduct` proves the probability bound needed for each of the two centered terms. If the profile fluctuation after root-n scaling is bounded in probability and its fitted multiplier tends to zero in probability, their product tends to zero in probability even when both use the same observations. The proof bounds the probability of a large product by the sum of the probabilities of a large fluctuation and a large fitting error. Theorem `profileFluctuationTail` supplies the fluctuation bound. For pairwise independent contributions with variance at most V, the probability that the centered sum exceeds M times the square root of the sample size in absolute value is at most V/M². This bound holds for every positive sample size. Theorem `profileRemainderSum` extends this argument to a fixed finite set of covariate profiles. If each profile contributes an error that tends to zero in probability on the root-n scale, their sum does too, even when profiles share fitted regression coefficients.

### What the standard error estimates

Theorem `oracleProfileSecondMoment` identifies the population variance target for finite conditional outcome distributions. In a profile with smoking probability p, let h be the profile’s treatment contrast minus the population ATE. The expected squared centered oracle score in that profile is h² plus the smoker outcome variance divided by p and the nonsmoker outcome variance divided by 1 − p. Averaging over profiles yields the oracle score variance. Theorem `oracleSampleVarianceLimit` proves that the sample variance of the scores evaluated at the true regression functions converges almost surely to this population variance under identical distributions, pairwise independence across subjects, and a finite second moment. We apply the strong law to the score and its square and include the n − 1 correction used by R.

Theorem `fittedScaleRatioTail` transfers consistency to the standard error computed from fitted scores. Let σ be the positive population standard deviation of the oracle score. If the relative fitted standard error differs from one by more than ε, either the root sum of squared fitted-minus-oracle score errors divided by √(n − 1) exceeds σε/2, or the relative oracle standard error differs from one by more than ε/2. The probability of the first event is controlled by mean squared score error, and the strong law controls the second. Once the fitted score variance converges in probability to a positive population variance, `inverseScaleOfVarianceLimit` proves that its reciprocal square root converges in probability to the reciprocal population standard deviation. This supplies the scale condition in the studentization theorem.

For the sample variance used in sd(tau), `scoreVariancePerturbation` bounds the effect of fitting the scores. If the sample variance of the true scores is B and the sample variance of the score errors is E, the fitted-score variance differs from B by at most E + 2√(B E). The bound uses the same n − 1 denominator as R.

Theorem `armScoreSquaredError` bounds each squared arm-score error by 2(AB)² + 2D²(y − m)², where m is the true arm mean at that covariate profile. Here A bounds the absolute difference between one and the fitted arm weight, B bounds the outcome prediction error, and D bounds the error in the arm weight. Both weights include the treatment-arm indicator. Averaging this inequality shows how uniform fitting errors and the average squared outcome residual control mean squared score error. The finite-profile proof above derives the rates and the studentized limit when both regressions are correct.

Which balance does the fitted logistic model enforce in the 401(k) example? Theorem `logisticOverlapBalance` uses the intercept and covariate score equations. Weighting participants by $1-\hat p$ and nonparticipants by $\hat p$ gives equal total weight and equal weighted means of each covariate in the fit, up to the solver tolerance. Refitting the chapter's model gave mean income of 43,406.12 dollars and mean age of 41.2799 years in each weighted group. These overlap weights emphasize people whose characteristics occur in both groups. The inverse weights used for the population ATE have a different balance target.

## Chapter 7. Matching

[Lean source](CausalEconometricsLean/Matching.lean). We match each treated person to one control. We give a control we use five times the weight of five controls we use once each. In reuseContrast we get the weights by writing out the average of the pair differences. In essBound we show that the effective sample size cannot exceed the number of controls we actually use. With replacement I get 82 distinct controls doing nearest-neighbour matching on the Lalonde data from MatchIt. I get an effective sample size of only 46.31258. We can do all this without knowing whether the matched groups have comparable potential outcomes.

Why call this a sample size? Fix the match. Assume outcomes for distinct donors are pairwise independent with the same variance. Divide that variance by the effective number of donors and we have the variance of the weighted control mean. See donorMeanVariance. For the 185 pairs in our example we get a standard deviation 1.999 times what we would get with 185 independent controls given equal weights. This is just the contribution of the controls.

Using the same nine covariate contrasts, eight meet the chapter’s balance threshold with replacement and five without. The fitted propensity score passes only with replacement. Across the 185 replacement pairs, treated participants were 1.71 years older on average, while the mean absolute age gap was 9.03 years. Theorem `matchDiscrepancyBound` shows how the latter number can enter a sensitivity calculation. If the difference in expected untreated earnings within each pair is bounded by $L$ dollars times its absolute age gap in years, the absolute mean discrepancy is at most $(1671/185)L$ dollars, approximately $9.03L$. This assumption bounds the entire pair discrepancy and would require justification if other covariates also matter.

Now take full matching for the ATT. Calculate the difference in means in each subclass. Weight by the subclass share of all treated people and we get the weighted difference of means. See fullMatchContrast. A covariate constant in each subclass has to balance. One varying within a subclass needn’t. In Lalonde the treated and weighted control shares agreed within 7e-18 in all 106 subclasses. We got 50.7646 for the effective number of controls.

With coarsened exact matching we kept only 65 of the 185 treated people in the Lalonde data. What if the 120 we left out gained \$1,000 more on average? We would have to add about \$649 to the effect for those we kept to get the effect for all the treated. We don’t know this \$1,000. We just multiply whatever difference we want to try by 120/185 as in discardedTreatedGap. Given the mean for those we kept, discardedEffectRange gives us the exact range of the full effect for any interval we assume for the mean of the others.

Why did entropy balancing and just-identified CBPS give the same control weights? Theorem `exponentialBalanceUnique` proves the uniqueness step. Suppose both methods start from the same positive base weights and return exponential weights with the same total and the same weighted totals for every included feature. Then they give the same weight to each control, even if redundant features allow different coefficient vectors. Theorem `entropyBalanceMinimum` verifies the optimization step. A positive exponential tilt that satisfies the balance equations minimizes relative entropy among all nonnegative weights with the same total and feature totals. A competing solution may give some controls zero weight. Theorem `balanceFeasibilityBound` gives a way to detect an impossible balance target. Pick any linear combination of the features. If its treated mean lies outside the range observed among controls, no set of nonnegative control weights summing to one can match all the requested means. Rerunning the chapter’s Lalonde example and normalizing each control group to total weight one gave a largest absolute weight difference of 2.89 × 10⁻¹⁴. All 429 control weights were positive. The smallest normalized weight was 0.0000437. Across the model-matrix columns, including the race indicators, the largest absolute difference between the weighted control mean and the treated mean was 1.60 × 10⁻¹² in units of the unweighted control standard deviation. The entropy-balanced control effective sample size was 98.46.

Theorem `exactBalanceSeparation` proves the converse feasibility result for any finite list of features. A separating linear combination exists whenever the treated mean cannot be matched by nonnegative normalized control weights. We checked how much positive weight every Lalonde control could receive simultaneously. Writing each weight as a common floor plus a nonnegative remainder, we maximized the floor with the original mean-balance and normalization equations. The optimum was 0.00034625, about 14.85% of the uniform weight. Substitution gave a maximum discrepancy below $5\times10^{-13}$ for the normalization and scaled feature means. The floor describes what is feasible across all balancing weights. Entropy balancing chooses its weights using a different objective.

Theorem `indicatorFloorCertificate` supplies an upper bound from one binary feature. If its treated share is $p$ and $m>0$ controls have that feature, their average normalized weight must be $p/m$. The floor can reach this value only if all $m$ weights equal it. For the Lalonde white indicator this gives $18/(185\cdot281)$. We also verified attainability with exact rational arithmetic on the stored covariate values. Give every control this floor, then add weight only to rows 226, 254, 381, 462, 533, 560, 572 and 584 (one-based row positions in MatchIt’s complete Lalonde data). Solving the nine normalization and feature equations for those eight increments gives positive values, the smallest about 0.006397, and all nine residuals are exactly zero. Together the bound and feasible weights certify the optimum.

For the same balance equations, `minimumSquaredBalance` verifies a certificate for maximizing effective sample size. If each normalized control weight equals the positive part of a linear combination of its features, including an intercept, and those weights achieve balance, then any other feasible weights increase the sum of squared weights by at least the squared distance between the two weight vectors. For the Lalonde data we minimized squared weights with a quadratic program. Using the 182 positive-weight rows to solve for the feature coefficients, we reconstructed the weights with exact rational arithmetic on the stored data and verified all nine balance equations. The certified maximum control effective sample size is 108.64218, compared with 98.46 under entropy balancing. [Reproduce both exact weight benchmarks](output/chapter7-weight-benchmarks.md).

Theorem `balanceAffineOutcome` verifies the outcome-model argument for entropy balancing. Suppose the expected untreated outcome in both groups equals an intercept plus the same linear combination of the balanced features. If the two groups have equal total weight and equal weighted feature means, their weighted mean predicted untreated outcomes agree exactly. Applying this result to earnings requires the common outcome model to hold. Theorem `oddsTiltTreatedMean` checks the separate treatment-model argument for a finite population of covariate profiles. With overlap and positive treated mass, weighting the control distribution by the true treatment odds reproduces the treated mean of any profile-specific quantity. If the log odds are linear in the balanced features, those weights have the entropy-balancing exponential form. The intercept cancels when the weights are normalized. Theorem `fittedTiltMeanLimit` connects this population calculation to a fitted mean on finitely many profiles. If the observed control frequencies, within-profile outcome means and fitted tilt coefficients converge, the normalized weighted mean converges to the corresponding population mean, provided its weight denominator is positive. Theorem `balancedTiltConsistency` drops the coefficient convergence assumption. Suppose the treated-to-control frequency ratio has the stated exponential form, both groups’ profile frequencies and the control outcome means converge, and every control profile has positive limiting mass. If the fitted log weights stay bounded and the balance errors tend to zero, the weighted control mean converges to the treated-profile average of the control outcome means. Redundant features may leave individual coefficients unidentified.

The matching and weighting methods in Chapter 7 can have different variances even when they target the same treated participants. Theorem `contrastVarianceDifference` compares two fixed weighted differences in means under pairwise independent outcomes. Each participant contributes their outcome variance times the difference between their two squared coefficients. Treated contributions cancel when both designs give them the same weights. In the Lalonde example, entropy balancing and nearest-neighbour matching with replacement both retained all treated participants with identical weights. Under a common conditional outcome variance across participants, the entropy-balanced difference in means has 0.576 times the variance of the matched difference. This is a design-based calculation conditional on the weights and the stated outcome model. The revised chapter reports this comparison.

The estimation-after-matching passage now explains why subclass clustering can raise or lower the estimated standard error. For a fixed scalar contrast and before finite-sample corrections, subclassVarianceDifference shows that clustering adds the within-subclass cross products of the observation scores to the variance estimate. Those products can have either sign. Both variance corrections appear in book commit `36e2268`.

Theorem `correctedMatchContrast` checks the unit-by-unit correction discussed at the end of the matching chapter. For each treated participant, we adjust the donor outcome by the difference in predicted untreated outcomes between participant and donor. The resulting average equals the treated mean of observed minus predicted outcomes minus the average control residual across donor assignments. A control used three times contributes its residual three times. This identity holds for any fixed predictions and establishes the arithmetic of the correction.

Theorem `nearestDonorStable` examines the discreteness of nearest-neighbour matching in the chapter’s with-replacement design. Hold the control pool fixed and perturb every fitted propensity score by at most $\epsilon$. The distance to each control can move by at most $2\epsilon$, so a gap greater than $4\epsilon$ between the nearest and second-nearest controls preserves the choice of donor. With $\epsilon=0.0001$, 129 of the 185 treated participants in the Lalonde fit met this sufficient condition. Twenty-four had an exact tie for nearest. A bootstrap that resamples the donor pool is a different perturbation: even with scores held fixed, a chosen donor can be absent. In 429 independent draws with replacement from the 429 controls, the expected number of the original 82 distinct matched donors omitted is $82(428/429)^{429}$, about 30. The revised chapter states the bootstrap warning for fixed-number nearest-neighbour matching and describes the conditional subclass-clustered inference used for the full-matching row.

In the LaLonde one-to-one match with replacement, 277 unordered pairs of treated participants shared a donor. One donor appeared 12 times. Theorem `donorPairVariance` shows how reuse changes the control mean's conditional variance when distinct donors are independent with common variance and the matches are fixed. Each shared pair adds twice the donor variance divided by the squared treated count. With 185 matched rows, the variance multiplier relative to 185 independent controls is $(185+2 \times 277)/185=3.995$. This corresponds to 46.3 effective controls. The calculation concerns the control component of the contrast.

We removed PSID196, the control matched to 12 treated participants, and matched the same 185 participants again. Holding the original propensity scores fixed changed 12 assignments and lowered the estimated earnings effect by 384.59 dollars. Refitting the propensity model after the deletion changed 85 assignments relative to the original match and lowered the estimate by 1,473.40 dollars. Theorem `rematchedATT` verifies that each change in the estimate equals the sum of the old donor earnings minus the new donor earnings over reassigned participants, divided by 185.

### When does a finite entropy fit exist?

Consider the `ebal` example in `matching.qmd`. Let $x_i$ be the control features, including an intercept, $p_i>0$ the base weights and $t$ the desired totals. [`finiteTiltIff`](oracle-clt/ProfileInference/EntropyDual.lean) proves

$$
\exists b,\quad \sum_i p_i e^{x_i^\top b} x_i=t
\quad\Longleftrightarrow\quad
\exists v,\quad v_i>0\ \text{for every }i,\quad \sum_i v_i x_i=t.
$$

Say we have two controls with values 0 and 1. To get a weighted mean of 0 we have to put all the weight on the first. No finite tilt does this. We can find a finite tilt iff we can balance with strictly positive weights on all the controls.

For the reverse implication, take any such $v$ and write $s_i=x_i^\top b$. The dual objective is $\sum_i(p_i e^{s_i}-v_i s_i)$. Each term tends to infinity in either direction. [`dualMinimum`](oracle-clt/ProfileInference/EntropyDual.lean) bounds all predictors in the sublevel set through zero. The predictors lie in a closed linear space, so this set is compact. Differentiating at the minimum gives the balance equations. Redundant columns cause no difficulty because we bound the predictors directly.

With an intercept, [`strictMinimum`](oracle-clt/ProfileInference/EntropyMinimum.lean) proves that any different feasible vector has strictly greater relative entropy. Competitors can give some controls zero weight. [`Model.ofBalance`](oracle-clt/ProfileInference/EntropyExistence.lean) adds full rank in each arm to obtain the nonsingular regression matrices used below.

### The LaLonde design

We encoded all 614 records in [Lean](oracle-clt/ProfileInference/LalondeData.lean). We used the intercept, age, schooling, Hispanic and white indicators, marriage, lack of a degree and earnings in 1974 and 1975. Multiplying each earnings column by $2^{47}$ preserves the stored values as integers. The [R calculation](report/chapter7-entropy-certificate.Rmd) reproduces the [integer data and certificates](output/chapter7-entropy-certificate.md). Lean checks all nine balance equations and a left inverse up to scale for nine selected rows in each arm. [The conversion proof](oracle-clt/ProfileInference/LalondeSound.lean) carries these checks over to the original real-valued design.

[`maximumFloor`](oracle-clt/ProfileInference/Lalonde.lean) proves that the largest attainable minimum normalized control weight is $18/51985$. This positive floor supplies the witness for existence. [`empiricalModel`](oracle-clt/ProfileInference/Lalonde.lean) verifies the design assumptions for the empirical frequencies. Theorems `uniqueCoefficients` and `uniqueWeights` give a unique finite coefficient vector and a unique entropy minimizer. The weights that maximize the floor and those that minimize entropy solve different problems.

The regression gives the controls total mass $m=185/614$. Write $v_i$ for the resulting masses and $q_i=v_i/m$. [`normalizedCriterion`](oracle-clt/ProfileInference/Lalonde.lean) gives

$$
\sum_{i:A_i=0}v_i\log\frac{v_i}{1/614}
=m\left(\sum_{i:A_i=0}q_i\log\frac{q_i}{1/429}+\log\frac{185}{429}\right).
$$

The two criteria rank all feasible weights in the same order. The proof concerns the empirical design. We examine numerical error below. The design alone cannot establish the causal assumptions.

### Entropy balancing and the treated population

The `lm-weightit` and `compare-methods` chunks in `matching.qmd` report an earnings contrast of 1,273 dollars. We reproduced the sandwich standard error of 770 dollars. The calculation includes the estimated weights and holds the treated covariates used for averaging predictions fixed. If we want the ATT in the population from which we sampled, the distribution of those covariates also varies across samples.

| LaLonde earnings in dollars | Estimate | Standard error | 95% interval |
|---|---:|---:|---:|
| Chapter calculation | 1,273.26 | 770.15 | [−236.21, 2,782.74] |
| Population ATT | 1,273.26 | 789.74 | [−274.61, 2,821.13] |

We use independent draws on a fixed finite set of records with positive masses $p_i$. Let $A_i$ indicate treatment, $x_i$ include an intercept and $\pi=\sum_i p_i A_i>0$. For the population result we assume strictly positive feasible control weights, full rank in both arms and positive variance for the regression contribution. The [entropy fit](oracle-clt/ProfileInference/EntropyFit.lean) assigns controls weights $w_i=\exp(x_i^\top b)$ satisfying

$$
\sum_i p_i(1-A_i)w_i x_i=\sum_i p_i A_i x_i.
$$

The intercept sets the weighted control total equal to the treated total. We use the same features in both arm regressions. Write $m_{ai}$ for their fitted values and $g_i=m_{1i}-m_{0i}$. [`Model.weighted`](oracle-clt/ProfileInference/EntropyTarget.lean) gives

$$
T=\frac{\sum_i p_i A_i g_i}{\pi}
 =\frac{\sum_i p_i\{A_i-(1-A_i)w_i\}Y_i}{\pi}.
$$

The adjusted estimate equals the weighted difference of means. It targets the treated mean of observed earnings minus the control conditional mean if either the control mean or the treatment log odds are linear in the balanced features. A causal interpretation requires consistency, conditional mean exchangeability for untreated outcomes and control overlap at treated profiles.

Why does holding the weights fixed also give 770 dollars here? A change in the log weights is linear in the regressors. Its product with the weighted control residuals sums to zero by the [outcome equations](oracle-clt/ProfileInference/EntropyDerivative.lean). The cancellation applies to this averaged contrast. It need not apply to individual regression coefficients.

[`Model.fixedRows`](oracle-clt/ProfileInference/EntropyVariance.lean) gives the first contribution below. When we update the averaging rows, we add the second.

$$
\begin{aligned}
R_i&=\frac{A_i(Y_i-m_{1i})-(1-A_i)w_i(Y_i-m_{0i})}{\pi},\\
C_i&=\frac{A_i(g_i-T)}{\pi}.
\end{aligned}
$$

The treated residual is orthogonal to the intercept and to $g_i$. Thus $\sum_i p_i R_i C_i=0$. Let $W=\sum_i p_i R_i^2$ and $V=W+\sum_i p_i C_i^2$. Substituting sample frequencies gives the [sandwich standard errors](oracle-clt/ProfileInference/HCZero.lean) $\sqrt{W/n}$ and $\sqrt{V/n}$. Variation in the treated covariates accounts for 4.90% of the estimated population variance.

[`lalondeInference`](oracle-clt/ProfileInference/EntropyCoverage.lean) proves the Wald limit for the population ATT with the full variance. If we use the chapter’s standard error for that target, the limiting coverage at critical value $c>0$ is

$$
P\!\left(|Z|\leq c\sqrt{W/V}\right),\qquad Z\sim N(0,1).
$$

[`Model.shortfall`](oracle-clt/ProfileInference/EntropyCoverage.lean) shows that this falls strictly below the nominal Gaussian probability whenever the population fitted contrast varies among treated profiles.

There is a separate interpretation of the chapter’s interval. If both arm means are correctly specified, [`treatedRowsCoverage`](oracle-clt/ProfileInference/EntropyRows.lean) proves nominal limiting coverage for the average conditional mean contrast over the treated covariates in each sample. That target varies with the sample. The probability statement averages over repeated samples.

I changed the probability of one record at a time and fitted the weights and the regressions again. I did this for all 614 records. All five derivative checks agreed to within 0.00025 dollars per unit of probability mass. In this first proof we solve the population and sample equations exactly. We can’t tell from these checks whether we specified the models correctly or what the coverage is for a sample the size of LaLonde. [R calculation](report/chapter7-entropy-inference.Rmd) · [Results](output/chapter7-entropy-inference.md).

### How accurate must entropy balancing be?

The adjusted estimate in `lm-weightit` and the Hájek estimate in the five-route comparison agree at exact balance. They react differently to small errors in the weights.

Keep the features fixed and include an intercept. Let $q_i$ be the observed record frequency, $b$ the returned tilt and $r$ the remaining balance error. We measure it in the same units as the estimating equations.

$$
r=\sum_i q_i\{(1-A_i)e^{x_i^\top b}-A_i\}x_i.
$$

Write $T(q,b)$ for the fitted regression contrast averaged over the treated rows. With exact arm regressions, [`Model.balanceBound`](oracle-clt/ProfileInference/EntropyQuadratic.lean) gives a constant $C$ such that, for $q$ near the population frequencies and $r$ near zero,

$$
\left|T(q,b)-T(q,\widehat b_q)\right|\le C\lVert r\rVert_\infty^2.
$$

Here $\widehat b_q$ solves the balance equations exactly. [`Model.perturb`](oracle-clt/ProfileInference/EntropyPerturbation.lean) gives a twice continuously differentiable solution as we vary the frequencies and the residual. Uniqueness recovers the returned coefficients from their residual. At exact balance, the weighted regression equations make the derivative with respect to $r$ zero. A bound on the change in this derivative gives the square in the inequality.

The Hájek estimate $H$ normalizes each arm separately. Let $\bar x_{0,w}$ and $\bar x_1$ be the weighted control and treated feature means. With $\widehat\beta_0$ the fitted control regression coefficients, [`hajekGap`](oracle-clt/ProfileInference/EntropyQuadratic.lean) proves

$$
T(q,b)-H=\widehat\beta_0^\top(\bar x_{0,w}-\bar x_1).
$$

The difference can be of first order in the imbalance left over. Try changing the tilt coefficient on standardized earnings in 1974 in the LaLonde data. We halved the change eight times. The last time the absolute error in the adjusted estimate went from 0.0000217 to 0.00000543 dollars. For Hájek it only went from 0.317 to 0.158 dollars.

For the adjusted estimate, [`Model.accurate`](oracle-clt/ProfileInference/EntropyNumerical.lean) gives a sufficient condition

$$
\sqrt n\,\lVert r_n\rVert_\infty^2\xrightarrow{p}0.
$$

Equivalently, the balance error is $o_p(n^{-1/4})$. The numerical error in the adjusted estimate then vanishes on the scale of the sampling error. We substitute the returned tilt into the residual and composition formulas above. [`numericalPopulation`](oracle-clt/ProfileInference/EntropyIntervals.lean) gives nominal limiting coverage with the full variance and the same shortfall with the fixed-row variance under the earlier conditions. [`numericalRows`](oracle-clt/ProfileInference/EntropyIntervals.lean) gives nominal limiting coverage for the sample’s treated covariates when both conditional means are correct. These results allow numerical balance error. They still assume exact regression solves.

### Checking the WeightIt gradient

WeightIt 2.0.0 uses its own columns $Z$, fits $\exp(-Zd)$ on controls and divides its gradient $g$ by the treated count. Let $X=ZM$ be our design and $\pi_n$ the treated share. For the same control weights and zero balance tolerances, [`gradientTransform`](oracle-clt/ProfileInference/EntropyGradient.lean) gives

$$
r_n=-\pi_n M^\top g,\qquad
\lVert r_n\rVert_\infty \le \pi_n\max_j\sum_k |M_{kj}|\,\lVert g\rVert_\infty.
$$

[`precisionFromGradient`](oracle-clt/ProfileInference/EntropyGradient.lean) proves that keeping this upper bound at most $1/\sqrt n$ eventually along every sequence of tables approaching the population suffices. This is a rate condition. It gives no dollar tolerance for one fit.

In the `ebal` example the default solver used rootSolve. We retained the intercept and standardized the remaining columns. The maximum absolute balance error was $2.58\times 10^{-13}$. The gradient bound was $1.30\times10^{-12}$. Direct BFGS gave a balance error of $1.73\times10^{-6}$. Both fits passed the check on this sample. WeightIt’s fixed gradient warning threshold of $10^{-4}$ alone cannot guarantee the rate.

WeightIt stacks the estimating equations to get its standard error. With the default fit I get 770.154531 dollars to six decimal places both from the package and by plugging in. With direct BFGS I get a difference of 0.00130 dollars. [R calculation](report/chapter7-entropy-accuracy.Rmd) · [Results](output/chapter7-entropy-accuracy.md).

### When all three fits are numerical

We now allow errors in both regressions as well as the tilt. Write $t_i=q_i A_i$, $u_i=q_i(1-A_i)w_i$ and $w_i=\exp(x_i^\top b)$. For the returned arm coefficients, let $e_{ai}=Y_i-x_i^\top\beta_a$. The two normal equation errors, in units of the full sample, are

$$
s_1=-\sum_i t_i x_i e_{1i},\qquad s_0=-\sum_i u_i x_i e_{0i}.
$$

[`errorBound`](oracle-clt/ProfileInference/EntropyJoint.lean) bounds the difference between the reported and exact adjusted estimates by a constant times

$$
E_n=\lVert r_n\rVert_\infty^2+
\max\{\lVert s_1\rVert_\infty,\lVert s_0\rVert_\infty\}.
$$

This holds locally in the table frequencies and equation errors. A regression error can change the estimate to first order. For example, increasing the treated intercept by one dollar raises the contrast by one dollar. [`accurate`](oracle-clt/ProfileInference/EntropyJointRate.lean) shows that $\sqrt{n}E_n\to 0$ in probability suffices for the same first-order sampling law. [`precisionFromScores`](oracle-clt/ProfileInference/EntropyChecks.lean) gives one sufficient check. Require $E_n\le 1/n$ eventually along every sequence of tables approaching the population.

### The stacked sandwich in WeightIt

For the unclustered `lm-weightit` calculation, WeightIt 2.0.0 uses centered differences for both derivatives involving the tilt. We work in its design coordinates with the positive exponent convention. A sign change converts the package coefficients to $b$. For relative step $\epsilon$ the half-width and effective derivative columns are

$$
h_j=\tfrac12\epsilon\max(1,|b_j|),\qquad
D_{ij}=\frac{\sinh(h_j x_{ij})}{h_j}.
$$

[`balanceColumn`](oracle-clt/ProfileInference/EntropyWeightIt.lean) and `outcomeColumn` verify the differences of the two score sums in real arithmetic. With analytic derivatives we use $D=X$.

Let $t$ and $u$ be the two vectors of masses and $D_i$ the column vector formed from row $i$ of $D$. Put $G(v)=\sum_i v_i x_i x_i^\top$. [`blockSolve`](oracle-clt/ProfileInference/EntropySandwich.lean) verifies the three systems for projecting the stacked equations onto the treated-row contrast.

$$
\begin{aligned}
G(t)k_1 &= X^\top t,\qquad G(u)k_0=X^\top t,\\
\left(\sum_i u_i x_i D_i^\top\right)d
 &= \sum_i u_i e_{0i}D_i(x_i^\top k_0).
\end{aligned}
$$

The last matrix need not be symmetric with centered differences. The order shown matches the package solve. Write $U_i=(1-A_i)w_i$ and $\pi_q=\sum_i t_i$. The fixed-row contribution is

$$
S_i=\frac{A_i e_{1i} x_i^\top k_1-U_i e_{0i}x_i^\top k_0
 +(U_i-A_i)x_i^\top d}{\pi_q}.
$$

We use the uncentered sum $\sum_i q_i S_i^2$ and divide by $n$ for the estimated variance of the contrast. To account for changes in the treated averaging rows we add $C_i$ to $S_i$ before squaring, using the returned coefficients and estimate in $C_i$.

With analytic derivatives, [`analyticPopulation`](oracle-clt/ProfileInference/EntropyJointCoverage.lean) and `analyticRows` recover the earlier limits under the same model conditions and the new error rate. For a fixed positive difference step, assume the population balance Jacobian in the last system is invertible and the working variance is positive. [`population`](oracle-clt/ProfileInference/EntropyJointCoverage.lean) gives limiting coverage for the population ATT at critical value $c$ as

$$
P\!\left(|Z|\le c\sqrt{W_D/V}\right),\qquad Z\sim N(0,1).
$$

Here $W_D$ is the population value of the chosen stacked sandwich and $V$ is the variance of the full derivative. If the control mean is linear, its residuals are orthogonal to every function of the covariate profile, including the difference columns. [`differencePopulation`](oracle-clt/ProfileInference/EntropyWeightIt.lean) then recovers the analytic limits. With both means correct, `differenceRows` gives nominal limiting coverage for the sample’s treated covariates.

We reproduced the LaLonde package standard error of 770.15453145 dollars. Evaluating the same differences with the hyperbolic sine formula gave 770.15453140. We also perturbed all three fits and enlarged the relative step to 0.2 to check matrix order. The largest discrepancy across projected rows was $5.68\times10^{-14}$ dollars. Transposing the last matrix raised it to 0.00410 dollars. The proofs use fixed features and real arithmetic. We checked the installed package’s feature transformations and floating-point calculations on the observed sample. The proofs do not cover changes in scaling across samples or floating-point rounding.

### A fixed difference step with correct odds

Consider [six equally likely records](oracle-clt/ProfileInference/EntropySix.lean). At each covariate value 0, 1 and 2 we observe one treated and one control record. Treated outcomes are zero. Control outcomes are 1, −2 and 1. We balance the intercept and the covariate. The true odds are one. The control mean is nonlinear. Both fitted regressions and the fitted log odds are zero.

The analytic variance is 4. There is no variation in the fitted contrast. With a positive step, the second difference column is nonlinear in the covariate. [`varianceFormula`](oracle-clt/ProfileInference/EntropySixVariance.lean) gives

$$
W_D=4+\frac43\{d_0^2+(d_0+d_1)^2+(d_0+2d_1)^2\}.
$$

The correction is nonzero because $\sinh(2h)>2\sinh(h)$ for $h>0$. [`overcoverage`](oracle-clt/ProfileInference/EntropySixVariance.lean) proves that even with exact fits, limiting coverage exceeds the nominal Gaussian probability at every positive critical value. At the default relative step of $10^{-8}$, a 256-bit calculation gives an excess variance of only $4.17\times10^{-34}$. This example shows why correct odds alone do not guarantee exact equality of the two variance formulas. [R calculation](report/chapter7-stacked-sandwich.Rmd) · [Results](output/chapter7-stacked-sandwich.md).

## Chapter 8. Nonparametric estimation

[Lean source](CausalEconometricsLean/Influence.lean). Say we keep the covariates fixed. In treatedDrift we calculate exactly how the errors in the propensity and outcome fits enter as a product in the treated-arm AIPW score. Why do we call the partially linear DoubleML score orthogonal? In equation 7 move both nuisance regressions a distance proportional to t. With the centering conditions in plrScoreDrift we get a change in the expected score proportional to t², exactly. We do this for a finite conditional distribution. In empiricalPLR we solve the sample equation for the slope provided we still have variation in treatment after residualizing. In the [DoubleML proof](#doubleml-partialling-out) we give prediction rates that suffice for the sampling limit. We also check why the [fixed forest](#fixed-forests-and-prediction-rates) we used can’t give us the rate we need for treatment.

In Chapter 8 suppose the working propensity is at least ε > 0. Multiply the two root mean squared errors and divide by ε. By Cauchy–Schwarz this bounds the treated-arm drift in absolute value. Either error can go to zero faster than the other. We prove this for a general covariate space in populationDriftBound.

For the ATT, `attControlNormalization` verifies the consequence of the control-share denominator in the installed `npcausal::att` function. Even with the true treatment odds, its conditional contribution to bias equals $p(m_0-f)[1/t-1/(1-t)]$, where $p$ is the conditional propensity, $t$ is the marginal treated share, and $f$ is the working control mean. Averaging this expression gives the population bias. The chapter’s ATT equation uses the treated share for both residual terms. On the same held-out predictions this gives 0.1824 (SE 0.0329); the package prints 0.1730 (SE 0.0529).

Theorem `attProfileDrift` verifies the chapter’s corrected ATT numerator at each covariate profile. Its expected value equals the true propensity times the conditional treatment effect when either the control outcome mean or the propensity is correct. With both fitted incorrectly, the remaining term is $(p-q)(m_0-f)/(1-q)$, where $q$ and $f$ are the working propensity and control mean. Summing the target over the simulated profile probabilities and dividing by the marginal treated share gives a population ATT of 0.19619. With the propensity as weight, `plrTargetGap` gives the population ATT minus ATE as the covariance of the propensity and conditional effect divided by the treated share. The grid calculation gives −0.00659.

Theorem `attRatioExpansion` separates the fitted ATT error into the sample mean oracle influence score, the change from fitting the nuisance functions, and the remainder from estimating the treated share. The last term is a product of the centered oracle numerator and the error in the treated share, divided by the product of the sample and population shares. On the chapter’s draw these three contributions are −0.018759, +0.005411, and −0.000473, summing to the ATT error of −0.013820 before rounding. Using the fitted ATT influence score gives SE 0.032924. Treating the sample treated share as fixed gives 0.033313.

SuperLearner’s default nonnegative least-squares method rescales the fitted weights by their sum. Theorem `ensembleNormalizationLoss` shows that, when the raw fit is stationary under scalar rescaling, this adds the mean squared raw prediction times the squared deviation of the rescaling factor from one to validation MSE. Theorem `normalizedEnsembleCounterexample` verifies a case with two binary observations where the normalized ensemble has MSE 100/121 and a single candidate has MSE 1/2. Running the installed method reproduced the normalized weights 10/11 and 1/11. On the chapter’s saved outcome SuperLearner fit, the raw weights summed to 1.0004381 and validation MSE changed from 0.1926051 to 0.1926052. A rate argument that compares the final ensemble with an individual learner must account for normalization as well as the change from validation to population risk.

For the squared-error validation criterion, `binaryPredictionRisk` splits conditional loss into binary outcome variance and squared error in the fitted probability. On 20,000 fresh subjects from the chapter’s design (seed 81), the saved full-sample outcome fit put all its weight on glmnet. Its estimated excess risk was 0.001299 (Monte Carlo SE 0.000014), compared with 0.185989 from binary outcome variation. This measures prediction for one training sample. Theorem `ensembleRiskTransfer` gives a way to control the change in risk even when validation selected the weights: if every pair of candidate residuals has its mean cross product increase by at most $\epsilon$ from validation to the target population, the increase for any convex combination is at most $\epsilon$. Applying the bound across training sample sizes requires control of these cross products, including changes between fold-specific fits and the full-data refits.

Inspecting `npcausal::att` 0.1.0 shows that its control outcome fit uses SuperLearner’s default Gaussian family. With the identity link, the pairwise-interaction GLM must be affine in $w_3$ when the other variables are held fixed. Theorem `controlMeanNotAffine` shows why this candidate cannot equal the true control mean even on the rounded support: at $w_1=w_2=0$, $w_4=5$, and $w_3=0,2,4$, the true probabilities have second difference −0.01386. On the same two folds, fitting this individual candidate gave held-out predictions ranging from −0.105 to 1.126. Its RMSE against the known control mean was 0.119. The propensity fit requests the binomial family. A rate for the complete outcome ensemble remains to be shown.

For the empirical-process term in the plug-in expansion, `finiteFoldTail` verifies the aggregation step for any fixed finite number of validation folds. If fold $k$ contains $n_k$ of the $n$ observations, its root-scaled error enters the full-sample root-scaled error with weight $\sqrt{n_k/n}$. The squared weights sum to one. Cauchy–Schwarz bounds the squared full error by the sum of the squared fold errors, so exceeding a sum of error thresholds requires at least one fold to exceed its own threshold. For fixed fold count, convergence in probability to zero in each fold therefore suffices. The training samples can overlap. Convergence within a fold still requires control of its fitted regression error on held-out observations.

For the chapter’s cross-fitted ATT, `attValidationExpansion` separates the numerator fitting error into the product of the two prediction errors and two residual terms. At a held-out covariate profile, the latter terms have mean zero conditional on the training data under independent sampling. One multiplies the treatment residual by the control-mean error; the other multiplies the untreated outcome residual by the error in the treatment odds. After division by the sample treated share, the three terms contribute 0.001086, 0.000884 and 0.003441 respectively on this draw. The identity was checked on all 1,000 observations using the known simulation probabilities. Theorem `attValidationSecondMoment` gives the conditional variance of the centered sum: if the two residual coefficients are $b$ and $c$, the variance is $p(1-p)b^2+(1-p)m_0(1-m_0)c^2$. Their covariance vanishes because the untreated outcome residual has conditional mean zero. This identifies the two mean-square errors needed for foldwise variance control.

For binary outcomes, `attValidationVarianceBound` connects the two nuisance prediction errors directly to the variance of the centered validation error in the ATT numerator. If both true and fitted control probabilities are at least $\delta>0$, that conditional variance is at most the squared control outcome prediction error divided by $4\delta^2$, plus the squared propensity error divided by $4\delta^3$. Averaging over validation profiles shows why mean-square consistency of both fits suffices for this variance to vanish under fixed overlap. The bias term still requires a product-rate condition.

Theorem `attScoreMeanSquare` gives the exact conditional mean squared change in the ATT numerator score when we replace the true regressions by fitted ones. At each held-out profile it equals the squared conditional bias plus the centered variance above. The treated participant’s outcome cancels from the score change. For controls, the two possible outcomes enter with their true conditional probabilities. Thus even when one correct model makes the bias zero, error in the other model can still change the score variance.

### Coverage of the cross-fitted ATT interval

[`crossFittedATT`](oracle-clt/ProfileInference/ATTFolds.lean) proves asymptotic coverage for the interval in `att-normalization`. Let $A_i$ indicate treatment, $t=E[A_i]>0$ and $S_i$ denote the ATT numerator evaluated at the true regressions. We assume the centered numerators $S_i-A_i\theta$ are independent and identically distributed with mean zero and finite positive variance. Here $\theta$ is the ATT. The binary treatment indicators have the same distribution and are pairwise independent. We allow each numerator to depend on its own treatment.

Write $F_i$ for the fitted numerator. We estimate the ATT and its influence values by

$$
\widehat\theta=\frac{\bar F}{\bar A},\qquad
\widehat\phi_i=\frac{F_i-A_i\widehat\theta}{\bar A}.
$$

The second formula accounts for estimation of the treated share. The strong law makes that share positive eventually with probability one. R’s formula requires a positive sample share. Theorem [`ratioLimit`](oracle-clt/ProfileInference/ATTCoverage.lean) applies `fittedATTShareLimit` and shows that Lean’s convention for division by zero on exceptional samples leaves the limit unchanged.

For each fold, set $D_i=F_i-S_i$ on validation rows and zero elsewhere. We assume the errors within that fold have the law of pairwise independent evaluations conditional on a training draw, including the split. Let $r$ bound their conditional second moments and $b$ bound their absolute conditional means. Both bounds may depend on the training draw, sample size and fold. We require $r\to 0$ and $\sqrt n\,b\to 0$ in probability. The number of folds stays fixed.

The proof of [`lossMoment`](oracle-clt/ProfileInference/CrossFit.lean) gives

$$
E\!\left[\frac{(\sum_i D_i)^2 + \sum_i D_i^2}{n}\,\middle|\,\text{training draw}\right]
\le 2r+nb^2.
$$

The two diagonal sums contribute at most $2r$. Conditional independence bounds each off-diagonal expectation by $b^2$. We apply Markov’s inequality within each training draw and integrate the resulting probabilities. Theorem `foldRates` then gives both a negligible change in the full numerator mean on the root-$n$ scale and a vanishing mean squared row error. Training samples can overlap.

By [`varianceLimit`](oracle-clt/ProfileInference/ATTVariance.lean), the empirical variance of the fitted influence values converges in probability to $\operatorname{Var}(S_i-A_i\theta)/t^2$. With $\widehat{SE}=\operatorname{sd}(\widehat\phi)/\sqrt n$ using divisor $n-1$ for the variance, the studentized error converges to a standard normal. The limiting coverage of $\widehat\theta\pm z\widehat{SE}$ is $\Pr(-z\le Z\le z)$ for a standard normal $Z$ and $z\ge 0$.

We [recomputed the interval](output/chapter8-att-inference.md) using the chapter’s two held-out prediction sets. The estimate was 0.182372 with SE 0.032924. The population influence variance was 1.043538 over the rounded covariate distribution, giving a reference SE of 0.032304 for 1,000 observations. The two folds contributed −0.11273 and 0.22207 to the change in the numerator mean multiplied by $\sqrt n$. These values describe one sample.

### Prediction rates for the ATT interval

[`nuisanceInference`](oracle-clt/ProfileInference/ATTInterval.lean) derives variance consistency and interval coverage from the two regression errors in Chapter 8, equation 4. We use independent, identically distributed subjects, binary treatment $A$ and an outcome in $[0,1]$. Let $p(X)$ be the true propensity and $m(X)$ the mean outcome among controls at $X$. We require positive treated share and positive influence variance. The [population target](oracle-clt/ProfileInference/ATTTarget.lean) is

$$
\theta=\frac{E[A\{Y-m(X)\}]}{E[A]}.
$$

Take the average outcome among the treated. For the same people predict from the control regression, average the predictions and subtract. To interpret this difference as the ATT we need the identification assumptions for the untreated potential outcome.

We fix the fold assignments in advance. They can change with sample size. For each fold, the functions $q$ and $f$ predict treatment and the control outcome using only subjects outside that fold. Theorem [`validationLaw`](oracle-clt/ProfileInference/ATTTraining.lean) shows why we can evaluate those functions on an independent copy of the validation subjects when computing the distribution of that fold’s errors. The proof starts with independent subjects and disjoint training and validation indices. It imposes no independence across fits.

At a fixed training draw, write $e_p$ and $e_m$ for the population root mean squared errors of $q$ and $f$ on a fresh profile. Both $1-p$ and $1-q$ must exceed or equal a common $\delta>0$, with $q\in[0,1]$. The control prediction $f$ may take any real value with finite mean squared error. Write $D$ for the fitted minus true numerator on a fresh subject. Then [`Fit.bias` and `Fit.secondMoment`](oracle-clt/ProfileInference/ATTNuisance.lean) give

$$
|E[D]|\le \frac{e_p e_m}{\delta},\qquad
E[D^2]\le \frac{e_m^2}{\delta^2}+\frac{e_p^2}{4\delta^3}.
$$

These expectations hold the training sample fixed. The first bound follows from Cauchy–Schwarz applied to $(p-q)(m-f)/(1-q)$. For the second, [`squareEnvelope`](oracle-clt/ProfileInference/ATTProfile.lean) isolates two terms whose expectations vanish by the definitions of $p$ and $m$. The factor $1/4$ bounds conditional outcome variance among controls.

By [`PredictionRates.validation`](oracle-clt/ProfileInference/ATTRates.lean), we need $e_p\to 0$, $e_m\to 0$ and $\sqrt n\,e_p e_m\to 0$ in probability in each fold. The two regressions can converge at different rates. These are sufficient conditions. Establishing them and uniform overlap for the chapter’s SuperLearner fits remains open.

We [replayed both folds](output/chapter8-att-inference.md) and checked all 1,000 pairs of saved predictions. We then drew 20,000 fresh profiles from the chapter’s covariate distribution. We held each fit fixed and averaged over treatment and control outcomes using their known conditional probabilities. The smallest true or fitted control probability on these profiles was 0.1052 in both folds. We used this value for $\delta$ on the empirical distribution of the fresh profiles.

| Validation fold | Propensity RMSE | Control RMSE | Mean of $D$ (MC SE) | Bound on $\lvert E[D]\rvert$ | Mean of $D^2$ | Bound on $E[D^2]$ |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 0.0454 | 0.1190 | −0.00165 (0.00009) | 0.05138 | 0.05247 | 1.72237 |
| 2 | 0.0602 | 0.0927 | 0.00492 (0.00014) | 0.05302 | 0.05298 | 1.55387 |

The two average errors in the numerators went in opposite directions. In absolute value each was less than a tenth of its bound. For the Monte Carlo standard errors we redrew just the covariates. We have only one training sample so we can’t verify either rate. Nor can we tell from the smallest fitted value whether we have uniform overlap.

### Estimating the treated share

Theorem `attShareVarianceCorrection` explains why estimating the treated share can move the ATT standard error in either direction. In the chapter’s R code, let $u_i$ be the uncentered score minus its sample mean and let $v_i=A_i/\bar A-1$. Both average to zero. The corrected influence score is $u_i-\widehat{ATT}v_i$. Its squared sum gains a term proportional to treatment variation and loses twice the cross product of the two terms. Dividing by $n(n-1)$ gives the change in the squared standard error reported by R.

### Paired inference for the ATT minus the ATE

In `paired-att-ate`, we estimate two effects on the same subjects. Let $\theta$ denote the ATT and $\beta$ the ATE. Theorem [`jointATTATE`](oracle-clt/ProfileInference/JointInterval.lean) proves a normal limit for every fixed linear combination of the two estimates and consistency of its estimated influence variance. It also proves consistency of the empirical covariance of the two fitted influence scores.

We keep the sampling and prediction conditions above but need overlap and the conditional mean equation in both arms. We need the product rate for the ATT and separately for each arm of the ATE. We use the same prespecified folds for all three but can use different regressions. In the saved results we got exactly the same predictions for the control outcome for every person. The predicted treatment probabilities differed by up to 0.000553.

For the ATE, [`armFormula`](oracle-clt/ProfileInference/JointArms.lean) writes the ATE score as the difference of two unnormalized ATT numerators. We use the original labels in the first numerator and reverse them in the second. The difference is the augmented treated outcome minus the augmented control outcome. This gives the two arm scores used by `npcausal::ate`. Their difference has population mean $\beta$ at the true regressions.

For the ATT, [`Study.linearize`](oracle-clt/ProfileInference/JointRatio.lean) accounts for the estimated treated share. Write $t=E[A]$ and let $S$ and $F$ be the true and fitted ATT numerators. When $\bar A>0$,

$$
\widehat\theta-\theta
=\frac{\bar S-\bar A\theta}{t}
 +\frac{\bar F-\bar S}{t}
 +\frac{t-\bar A}{t}(\widehat\theta-\theta).
$$

The last two terms vanish in probability after multiplication by $\sqrt n$. The first term averages the ATT influence values. Subtracting the ATE expansion on the same subjects preserves their covariance.

Let $V$ and $W$ be the population influence functions for the ATT and ATE. Theorem [`pairedATTATE`](oracle-clt/ProfileInference/JointInterval.lean) gives the limiting coverage of the chapter’s interval when

$$
\operatorname{Var}(V-W)
=\operatorname{Var}(V)+\operatorname{Var}(W)-2\operatorname{Cov}(V,W)>0.
$$

We estimate the standard error by dividing the sample standard deviation of the paired influence differences by $\sqrt n$. At a critical value of 1.96, coverage converges to $\Pr(-1.96\le Z\le 1.96)$ for a standard normal $Z$.

We [checked the two saved fits](output/chapter8-paired-inference.md) and reproduced the gap of −0.011964 with interval [−0.023677, −0.000251]. The fitted influence scores had correlation 0.98368. Omitting their covariance would raise the standard error from 0.005976 to 0.045635, a factor of 7.64. Theorem `pairedEffectScoreVariance` verifies the finite-sample variance identity.

We averaged over the four treatment and outcome pairs for each of the 80,036,004 covariate profiles in the simulation. I get −0.006593 for the population difference and 0.029678 for its influence variance. Divide by 1,000 and take the square root to get 0.005448 for the reference standard error. We were off by −0.005371. I get −0.001780 from the oracle scores, 0.005278 from fitting the ATT, −0.008530 from subtracting the ATE fit and −0.000340 from estimating the share. This is one sample. We still don’t know the prediction rates for the SuperLearner combinations used here.

### Information bounds for the ATE and ATT

For Chapter 8, equations 2 and 4, we allow general measurable covariates, binary treatment and outcomes in $[0,1]$. Write $e=P(A=1\mid X)$, $m_a=E[Y\mid X,A=a]$, $p=E[A]$ and $\psi_a=E[m_a]$. For the ATT we assume $p>0$ and $1-e\geq\delta>0$. For both arm means and their difference we also require $e\geq\delta$. We differentiate the observed distribution. A causal interpretation of these targets requires the identification assumptions in the book.

Choose any bounded measurable function $s$ with $E[s]=0$. Give each observation weight $w_t=1+ts$. For all sufficiently small $|t|$, [`Score.law`](oracle-clt/ProfileInference/PathScore.lean) proves that the weights are positive and define a probability law. Theorem [`Score.dqm`](oracle-clt/ProfileInference/PathRegular.lean) verifies differentiability in quadratic mean,

$$
E\left[\left(\sqrt{w_t}-1-\tfrac{1}{2}ts\right)^2\right]=o(t^2).
$$

Thus the path has score $s$ and information $E[s^2]$ per observation. We write $E_t$ for expectation under this law.

The control regression changes along the path. Theorem [`conditionalMean`](oracle-clt/ProfileInference/PathMean.lean) constructs $m_{0,t}$ by conditioning under the measure with weight $w_t(1-A)$. By [`Regression.unique`](oracle-clt/ProfileInference/PathVersion.lean), two versions agree almost surely under the original covariate distribution. If $|s|\leq M$, [`Regression.stability`](oracle-clt/ProfileInference/PathError.lean) gives

$$
E|m_{0,t}-m_0|\leq |t|M/\delta.
$$

We obtain the bound by multiplying the control regression equation by the sign of the change divided by $1-e$. This avoids differentiating the regression itself.

Let $N_t=E_t[A(Y-m_{0,t})]$ and $B=\{A-(1-A)e/(1-e)\}(Y-m_0)$. Theorem [`numDerivative`](oracle-clt/ProfileInference/PathNumerator.lean) uses the bound above to show

$$
|N_t-N_0-tE[sB]|\leq t^2 M^2/\delta^2.
$$

Since $E_t[A]=p+tE[sA]$, differentiating $N_t/E_t[A]$ explains why the ATT correction uses the individual treatment indicator. Theorem [`attGradient`](oracle-clt/ProfileInference/PathEffects.lean) gives the derivative $E[s\phi_{ATT}]$, where

$$
\phi_{ATT}=\frac{B-A\psi_{ATT}}{p},\qquad \psi_{ATT}=N_0/p.
$$

For the control mean we differentiate $E_t[Y]-N_t$. Reversing treatment labels gives the treated mean. Theorems `armGradient` and `ateGradient` give

$$
\phi_a=m_a-\psi_a+\frac{\mathbf{1}\{A=a\}}{P(A=a\mid X)}(Y-m_a),
\qquad \phi_{ATE}=\phi_1-\phi_0.
$$

By [`Gradient.unique`](oracle-clt/ProfileInference/PathInformation.lean), these are the unique centered integrable functions representing the derivatives on every bounded score path, up to null sets. For any fixed linear combination $T$ of the ATT and ATE, let $\phi$ be the same combination of their influence functions. With positive variance, `Gradient.sharp` proves

$$
\max_{s:\,E[s^2]>0}\frac{\{T'(0;s)\}^2}{E[s^2]}=E[\phi^2].
$$

The maximum ranges over the bounded centered scores above. The score $s=\phi$ attains it. Under the sampling and prediction conditions for paired inference, [`crossFitInformation`](oracle-clt/ProfileInference/PathEfficiency.lean) proves that the limiting variance of the scaled estimator equals this maximum and that the fitted score variance converges to it. We next compare this variance with those of other regular limits.

We [recomputed both targets under positive and negative perturbations](output/chapter8-path-information.md) across all 80,036,004 profiles. At a step of 0.0001, the maximum absolute discrepancy between the nine numerical derivatives and their predicted values was $7.7\times10^{-12}$ after rounding. The information bounds were 1.043538 for the ATT, 0.995068 for the ATE and 0.029678 for their paired difference. The covariance of 1.004464 accounts for the smaller variance of the difference.

### Efficiency under local alternatives

Under these conditions we can’t improve on the limiting variance by using another regular estimator with a limit law with finite second moments. We show the cross-fitted estimators attain the bound for the [ATT, ATE and their fixed linear combinations](oracle-clt/ProfileInference/LocalEfficiency.lean). For the ATT alone we need overlap only for controls. We don’t assume convergence of finite-sample variances.

Let $T$ be the target, $D_n$ an estimator and $\phi$ the gradient at the original law $P$. For a bounded centered score $s$ and fixed real $h$, use the one-subject law $P_{n,h}$ with density $1+hs/\sqrt n$ relative to $P$. This density is positive for all sufficiently large $n$. By [`localProduct`](oracle-clt/ProfileInference/LocalLaw.lean), the likelihood ratio

$$
R_{n,h}=\prod_{i=1}^n\left(1+\frac{h}{\sqrt n}s(Z_i)\right)
$$

gives independent observations with this law. We call $D_n$ [regular](oracle-clt/ProfileInference/LocalShift.lean) if, under these alternatives,

$$
\sqrt n\{D_n-T(P_{n,h})\}\ \Rightarrow\ L
$$

with the same limit law $L$ for every bounded centered $s$ and every fixed $h$. This definition concerns the linear density paths above. We allow a biased or non-Gaussian limit.

#### The variance lower bound

Take $s=\phi$ and $v=E[\phi^2]$. The target moves by $hv$ on the root-n scale. Theorem [`likelihoodBound`](oracle-clt/ProfileInference/LocalMoment.lean) gives $E[R_{n,h}^2]=(1+h^2v/n)^n\leq\exp(h^2v)$ for positive $n$. For any bounded statistic $G$, expanding $E[(R_{n,h}-1-hG)^2]\geq 0$ gives

$$
2h\{E_{n,h}[G]-E[G]\}
\leq \exp(h^2v)-1+h^2 E[G^2].
$$

Let $X$ have law $L$ and $m=E[X]$. We [clip](oracle-clt/ProfileInference/LocalClip.lean) the statistic $\sqrt n\{D_n-T(P)\}-m$ to $[-k,k]$. For each cutoff, regularity gives the two limits by clipping $X+hv-m$ and $X-m$. We then let $k$ increase. The means differ by $hv$ and the second moment at the original law is bounded by $\operatorname{Var}(X)$. Thus

$$
2h^2 v\leq \exp(h^2v)-1+h^2\operatorname{Var}(X).
$$

Divide by $h^2$ and let $h$ approach zero. Theorem [`Gradient.lowerBound`](oracle-clt/ProfileInference/LocalBound.lean) gives $\operatorname{Var}(X)\geq v$. Regularity along this single path suffices for the inequality. Competing estimators need no linear expansion.

#### Why the cross-fitted estimators attain the bound

We use the expansion at the original law and the same prediction rates as for paired inference. Write $d=E[s\phi]$. Under the local law the sum $n^{-1/2}\sum_i\phi(Z_i)$ acquires a shift $hd$. To see why, let $u$ be a real frequency and write

$$
A(r)=E[\exp(iur\phi)],\qquad B(r)=E[s\exp(iur\phi)].
$$

By [`transformDerivative`](oracle-clt/ProfileInference/LocalFourier.lean), $B(0)=0$ and $B'(0)=iu d$. At $r=1/\sqrt n$ the characteristic function of the sum is $\{A(r)+hrB(r)\}^n$. The factor $A(r)^n$ has the original Gaussian limit. The [remaining factor](oracle-clt/ProfileInference/LocalPower.lean) converges to $\exp(iuhd)$. Centering at the moving target [cancels this shift](oracle-clt/ProfileInference/LocalRegular.lean).

The likelihood second moment stays bounded at each fixed $h$. By [`localTransfer`](oracle-clt/ProfileInference/LocalTransfer.lean), the error in the linear approximation therefore makes a vanishing contribution to the characteristic function under the local law. Theorem `regularOfLinear` gives the same centered normal limit for every path. Theorems `attEfficient`, `ateEfficient` and `contrastEfficient` combine this result with the lower bound. These conclusions depend on the stated prediction rates. We have not established those rates for the fitted SuperLearner combinations.

#### An exact shift for the ATE

When $s=\phi_{ATE}$, the conditional mean of $s$ is $m_1(X)-m_0(X)-\psi_{ATE}$ in both arms. The tilt changes the covariate distribution but preserves the propensity. In the proof, [`ateBalanced`](oracle-clt/ProfileInference/LocalATE.lean) gives $E[s\{A-e(X)\}b(X)]=0$ for every bounded measurable $b$. This cancels the remainder for both arm means. Theorem `exactATE` gives

$$
\psi_{ATE}(P_t)=\psi_{ATE}(P)+t\operatorname{Var}(\phi_{ATE})
$$

for every $t$ with strictly positive weights. There is no approximation error in this identity.

We [integrated the local laws](output/chapter8-path-information.md) for $h=1$ and $n=1{,}000$, $10{,}000$ and $100{,}000$. Each target used its own influence function as the direction. The scaled ATE shift agreed with its influence variance (0.995068 rounded) to within $2.6\times10^{-14}$ before rounding. The absolute error in the scaled ATT shift fell from 0.000624 to 0.000062. For the paired difference it fell from 0.000137 to 0.000014. At frequency one, the characteristic function of the recentered oracle sum moved closer to its Gaussian limit for all three targets.

### Validation and influence functions

Theorem `trainingValidationTail` integrates the fixed-fit probability bound over independent training and validation samples. Suppose the conditional validation variance exceeds $d$ only on a measurable set of training samples with probability $b$. Conditional Chebyshev on its complement bounds the joint probability of a root-scaled centered error above $c$ by $b+d/c^2$. Thus convergence of the training-dependent variance to zero in probability suffices, even when its expectation is uncontrolled.

Is it enough to split the sample? Keep the training fit fixed. Say the validation errors are pairwise independent with the same finite variance v. Center the validation mean and multiply by the square root of the number of validation observations. Its variance is v. So the probability we exceed any c > 0 in absolute value is at most v divided by c squared. See validationErrorTail. For this empirical-process term we would be done if v went to zero. Splitting alone doesn’t tell us this. With two folds we have two such means. To put them on the full sample scale multiply each by the square root of the fraction in its fold and add. Suppose the absolute value of the sum exceeds c. At least one of the two scaled fold means before weighting has to exceed half of c in absolute value. So we can just add the two probabilities at half of c to get a bound. Convergence in probability in each fold suffices. We didn’t need the errors in the two folds to be independent or the folds to have the same size.

In treatedMeanPath we vary the observed distribution and differentiate the standardized treated mean. We use finitely many covariate groups with some treated people in each. Now take finitely many possible outcomes too. In treatedInfluencePairing we get the derivative by multiplying the change in probability in each cell by the centered treated-arm influence function and adding. Could another centered function give us all the same derivatives? Take all cells to have positive probability. In finiteScorePath we can construct a local path for any centered score we like. In finiteInfluenceUnique we show this pins down the function in every cell in the unrestricted model. Square the target derivative and divide by the Fisher information along the path. How large can we make this ratio? If the influence function has positive variance we can use it for the score and get exactly that variance. In finitePathInformationBound we show we can’t do better.

Suppose we know the propensity p within a covariate group. What do we lose by using the wrong outcome regression? Take the variance of the outcome among the treated and divide by p. To this add the squared error in predicting the treated mean times (1 − p)/p. In treatedScoreVariance we get exactly this conditional variance for the augmented score with a finite distribution of the treated outcome. Under overlap only the true mean minimizes it in this family. For the [comparison with regular estimators](#efficiency-under-local-alternatives) we vary the law locally.

For the difference in contrastScoreVariance we again work within a group. Subtract each true outcome mean from its fitted value and call the errors e1 and e0. Square the sum (1 − p)e1 + p e0 and divide by p(1 − p). This is the excess variance. Say half the people are treated. Overestimate one mean by the same amount as we underestimate the other and we get the very same variance as with both means right.

For the normal approximation, fittedCDFBound compares a statistic using estimated nuisance functions with the corresponding statistic using the true functions. At each cutoff, three terms bound the fitted distribution error: the oracle distribution error, the change in the target cumulative probability when the cutoff shifts by the chosen tolerance, and the probability that fitting changes the statistic by more than that tolerance. The bound permits dependence between the two statistics. Theorem `fittedCDFUniformLimit` transfers a uniform distributional approximation from the oracle to the fitted statistic. It assumes that the two statistics differ by a quantity tending to zero in probability and that the limiting distribution function has bounded increments proportional to the change in cutoff, as the normal distribution does. The resulting approximation holds at every cutoff with one common error bound. The [oracle central limit theorem](oracle-clt/OracleCLT.lean) supplies the Gaussian limit for the root-n error of the oracle mean under independent, identically distributed subjects, a measurable score with finite second moment, and a score expectation equal to the population ATE. The limiting variance is the population score variance. This proof uses the central limit theorem in mathlib 4.36. Build it with `cd oracle-clt && lake build`. The companion theorem `fittedATEStudentizedLimit` transfers this limit to the fitted estimate divided by its estimated standard error after centering at the population ATE. It requires the root-n difference between the fitted and oracle estimates to vanish in probability and the inverse scale $1/(\sqrt{n}\,\widehat{\mathrm{SE}})$ to converge in probability to the reciprocal population score standard deviation. Both estimates can use the same sample. Theorem `fittedWaldCoverage` then proves that the probability that the reported interval contains the population effect converges to the standard normal probability between its two critical values, assuming a positive standard error. Choosing the 97.5th percentile gives limiting coverage of 95%. Verification of these two conditions for the particular R fit remains open. In the book’s ensemble call, tmle 2.1.1 sets `cvQinit = TRUE`. Its `estimateQ` function selects the active learners and their combination weights using the full dataset, then refits the active learners on training folds and combines their held-out predictions using those weights. Its `estimateG` function uses SuperLearner’s full-fit predictions on the original treatment rows. Thus the proof for two nuisance functions trained independently of each evaluation fold cannot be applied directly to this call. Theorem `sameSampleScoreBound` gives one route for the chapter’s rounded covariates and binary treatment and outcome. Take the difference between a fitted score function and the oracle score on each possible observation. The difference between its sample and population averages is bounded by the largest absolute score discrepancy times the sum of absolute cell-frequency errors. This inequality holds for each realized score function, including one fitted on the same observations. For predictions that vary by fold, it applies separately to each fold and its score function. Theorem `sparseProfileDiscrepancy` shows why this bound is weak at the simulated sample size. Each rounded covariate profile has probability at most 1/80,000,000 under the stated design, and a dataset of 1,000 subjects can contain at most 1,000 distinct profiles. At least 99.99875% of the population probability therefore falls outside the observed profiles. The sum of absolute cell-frequency errors is at least 1.999975, close to its maximum of 2. A large bound can coexist with an accurate fitted estimate. Quantifying accuracy here requires information about how the learners generalize across profiles.

Theorem `oracleSampleVarianceLimit` proves that the usual sample variance of the oracle scores converges almost surely to their population variance. Pairwise independence, identical distributions and a finite second moment suffice. We apply the strong law to the scores and their squares. The sample variance computed from fitted scores still requires a bound on the error from fitting.

Theorem `fittedScoreMomentBound` compares the fitted and oracle scores on the same rows, even when those rows were used for training. Center each set of scores at its own sample mean. Let $V_f$ and $V_o$ be their variances with divisor $n$, and let $D$ be the mean squared difference between the centered scores. Then $(V_f-V_o-D)^2 \leq 4V_oD$. Theorem `fittedScoreVarianceLimit` proves that if $D$ tends to zero in probability and the oracle variance converges almost surely to a finite value, the fitted variance converges in probability to that same value. Theorem `fittedSampleSEScale` carries this result through R’s sample standard deviation calculation. For a consistent centered second moment with divisor $n$, applying the divisor correction to $n-1$ and taking the square root gives a consistent estimate of the population score standard deviation. This is the limit of the reported standard error multiplied by the square root of the sample size. Whether the chapter’s fitted learners achieve this error condition remains open.

On the 1,000 observations in Chapter 8’s seeded TMLE example, we reconstructed the oracle augmented score from the generating treatment probability and both generating outcome means. We compared it with the cached TMLE influence score after centering each at its sample mean. The centered mean squared difference was 0.03430. Using divisor $n$, the fitted and oracle variances were 0.88727 and 1.02843. Their absolute difference of 0.14117 was below the theorem’s upper bound of 0.40994. Using the usual sample variance, the fitted standard error was 0.02980 and the oracle standard error on the same observations was 0.03209. This comparison measures the discrepancy on one draw. Convergence concerns what happens as sample size increases.

Theorem `binaryOracleScoreBound` shows how overlap controls the oracle score. If each arm has probability at least δ, the observed outcome can change the centered conditional effect by at most 1/δ. Theorem `boundedOracleLindeberg` verifies the Lindeberg condition for uniformly bounded oracle scores. For any positive ε, the cutoff ε√n eventually exceeds the bound, so the tail contribution to the second moment is zero.

For the binary-outcome simulation, `binaryOracleMoments` enumerates the four treatment–outcome cells at each covariate profile to compute the first two moments of the influence score at the true regressions. Centering by the population ATE gives unconditional mean zero. Theorem `binaryOracleSecondMomentPos` shows that the conditional second moment is strictly positive wherever both treatment arms are possible and at least one arm has an outcome probability strictly between zero and one. The logistic probabilities in this simulation satisfy these conditions at every profile, so the oracle variance used to standardize the estimate is positive. The smallest treatment-arm probability is 0.10433, so the score is bounded and all its absolute moments are finite. Averaging the second moment over the rounded covariate grid gives population variance 0.99507 and a standard error of 0.03154 for the mean of 1,000 independent oracle scores. This provides a population benchmark for the fitted TMLE standard error of 0.02980. As a repeated-sampling check on the oracle interval, we drew 100 independent datasets of size 1,000 from the chapter’s rounded-covariate design (R seeds 20261212 through 20261311). In each dataset we used the true outcome and treatment probabilities to compute the augmented score. Its mean plus or minus the 97.5th standard normal percentile times its sample standard error covered the population ATE in 96 of 100 datasets. The mean standard error was 0.03155. On those same datasets the fitted TMLE interval covered the population effect 91 times (exact 95% Monte Carlo interval 83.6% to 95.8%). Its mean standard error was 0.02982. Five datasets were covered only by the oracle interval and four by neither interval. The paired coverage difference was −5 percentage points with Monte Carlo standard error 2.19 points. These estimates describe this simulation design. [Read the coverage report](output/chapter8-coverage.html) or [download the 100 paired results](output/chapter8-coverage.csv).

For the TMLE example, `targetedATEEquation` checks the sample estimating equation. Averaging the difference between the updated treated and untreated predictions gives the plug-in ATE. At that value, the empirical mean influence function equals the difference between the two inverse-probability-weighted arm residual means. Using the saved predictions and treatment probabilities from the chapter’s 1,000 observations gives an ATE of 0.1884625 and residual means of 4.25 × 10⁻¹⁷ and 9.17 × 10⁻¹⁸. Thus the fitted update solves the equation to numerical precision. The sample standard deviation of the fitted influence scores divided by √1000 reproduces the package standard error of 0.0298019. Using the 97.5th standard normal percentile reproduces both interval endpoints, 0.1300518 and 0.2468732. Book commit `363e251` records this calculation and clarifies the sampling and fitting conditions for inference. Agreement with the separately fitted AIPW estimate remains a finite-sample comparison.

### DoubleML partialling out

Theorem [`doubleMLPLR`](oracle-clt/ProfileInference/PLRInterval.lean) proves asymptotic normality, variance consistency and interval coverage for the pooled estimator in Chapter 8, equation 7. We use one partition with a fixed number of folds. The chapter uses five. Subjects are independent and identically distributed. Each fold’s regressions use only the training subjects. We take the partition as fixed and allow the training sets to overlap.

Write $e(X)=E[A\mid X]$ and $l(X)=E[Y\mid X]$. For a held-out subject, let $q$ and $f$ be the two predictions. We pool the residual products across all subjects before dividing.

$$
F_i=(A_i-q_i)(Y_i-f_i),\qquad
G_i=(A_i-q_i)^2,\qquad
\widehat\theta=\bar F/\bar G.
$$

We assume treatment, outcome and predictions lie in $[0,1]$. We require $d=E[(A-e)^2]>0$. For binary treatment, [`weightedTarget`](oracle-clt/ProfileInference/PLRTarget.lean) gives the slope as $E[e(1-e)\tau]/d$ under the conditional mean equations for the two arms. A profile with deterministic treatment receives zero weight. The proof does not require a uniform lower bound on either treatment probability.

Let $r_e$ and $r_l$ be the population root mean squared prediction errors for a fixed training draw. The sufficient conditions for each fold are

$$
r_e\to 0,\quad r_l\to 0,\quad
\sqrt n\,r_e r_l\to 0,\quad \sqrt n\,r_e^2\to 0
$$

in probability over training draws. To see why the last condition appears, replace the true regressions in the numerator by their predictions. Theorem [`productDrift`](oracle-clt/ProfileInference/PLRMoments.lean) gives the expected change as $E[(q-e)(f-l)]$. For the denominator, we use the treatment residual twice. Its expected change is $E[(q-e)^2]$. Theorem `productRisk` bounds the mean squared change in the numerator by $2(r_e^2+r_l^2)$ and in the denominator by $4r_e^2$. Theorem [`crossRates`](oracle-clt/ProfileInference/PLRLearner.lean) transfers these bounds from a fresh subject to the pooled validation rows.

Let $S=(A-e)\{Y-l-\theta(A-e)\}$ and $\widehat S_i=F_i-\widehat\theta G_i$. The limiting variance of $\sqrt n(\widehat\theta-\theta)$ is $\operatorname{Var}(S)/d^2$. Theorem [`Equation.fittedRows`](oracle-clt/ProfileInference/PLRVariance.lean) controls the additional score error when we substitute the estimated slope. With positive score variance, the following standard error gives a studentized statistic with a standard normal limit.

$$
\widehat{SE}=\sqrt{\frac{n^{-1}\sum_i \widehat S_i^2}{n\bar G^2}}.
$$

I wanted to check the reference standard error for 1,000 observations. When we [reran DoubleML 1.0.2](output/chapter8-doubleml-plr.md) with the same seed we saved the predictions too. We got the same 1,000 scores and both score components as in the cache. I get 0.192567 for the slope, 0.031362 for the SE and [0.131099, 0.254035] for the 95% interval. What should we compare these to? Integrating over the distribution of the rounded covariates I get 0.210191 for the population slope and 0.031774 for the reference SE.

Our slope was off by −0.017624. The true score accounts for −0.019818. We get 0.003137 from the product of prediction errors, −0.005124 from the squared propensity error and 0.003305 from the centered score change due to fitting. We have 0.000875 left for the denominator correction. Efficiency for this partially linear target remains open.

### Fixed forests and prediction rates

Theorem [`noForestRates`](oracle-clt/ProfileInference/ForestRates.lean) rules out the treatment prediction condition in `doubleMLPLR` when we keep the chapter’s 500 trees and maximum depth five as the sample grows. We use the rounded covariate distribution in `npcausal2`. The result holds for every choice of thresholds and terminal predictions in an average of such regression trees. It concerns the four original covariates in `doubleml2`. The preceding `npcausal` examples combine several learners.

Fix $w_1=0$ and $w_2=1$. Vary $w_3$ and $w_4$ from 1 to 3.56 in steps of 0.01. This gives 257 points on each axis and 65,536 cells. For a function $f$ on the grid, write

$$
D_{ij}f=f_{i+1,j+1}-f_{i+1,j}-f_{i,j+1}+f_{i,j}.
$$

This measures how much the change along one axis varies as we move one step along the other. By [`Ranger.slice`](oracle-clt/ProfileInference/ForestSlice.lean), a split on a fixed covariate picks one branch. Each remaining split cuts a rectangle along one axis. A leaf contributes a constant on a rectangle and zero outside it. Its mixed difference can be nonzero only where the cell crosses a boundary on both axes, at most four cells. Theorem [`Ensemble.bound`](oracle-clt/ProfileInference/Forest.lean) gives at most $4\cdot 2^5\cdot 500=64{,}000$ such cells across the entire forest.

The true propensity $e$ has strictly negative mixed differences on all 65,536 cells. The log odds at the lower left corner of cell $(i,j)$ are $0.3+0.0015i+0.0035j$. Write $u$ for the corresponding odds and let $a=\exp(0.0015)$ and $b=\exp(0.0035)$. By [`oddsMixed`](oracle-clt/ProfileInference/ForestGrid.lean),

$$
D_{ij}e=\frac{u(a-1)(b-1)(1-abu^2)}
{(1+u)(1+au)(1+bu)(1+abu)}<0.
$$

All three factors $u,a,b$ exceed one. On a cell with $D_{ij}q=0$, at least one corner has absolute prediction error at least $|D_{ij}e|/4$. Take the minimum of this bound over the finite grid. It is positive. Every corner has probability $1/80{,}000{,}000$ under the rounded design. Thus [`Design.riskFloor`](oracle-clt/ProfileInference/ForestRates.lean) gives a constant $\delta>0$ such that $E[(q-e)^2]\geq\delta$ for every training sample. The corner may change with the sample. The bound stays fixed.

We [checked every split in the 2,500 fitted treatment trees](output/chapter8-forest-rates.md). The leaf averages reproduced all 1,000 held-out predictions to within $1.4\times10^{-15}$. Across folds, 1,139 to 1,432 cells had fitted mixed differences exceeding $10^{-12}$ in absolute value. The proof’s lower bound from a single corner is about $2.9\times10^{-23}$ in squared-error units. It rules out convergence to zero but tells us little about the error at a sample size of 1,000.

### The population slope with a fitted propensity

Hold the fitted functions fixed and average over a fresh subject. Write $m=E[(q-e)^2]$ and let $d$ be the true average residual treatment variance. With the true outcome regression, [`oracleOutcome`](oracle-clt/ProfileInference/ForestSlope.lean) gives the population slope $\theta d/(d+m)$. When $d>0$ and $\theta>0$, the gap below the target is at least $\theta\delta/(d+\delta)$.

Theorem [`forestAttenuation`](oracle-clt/ProfileInference/ForestSlope.lean) allows an estimated outcome regression. If its population RMSE is at most $\theta\sqrt{\delta}/2$, Cauchy–Schwarz bounds the additional numerator term by $\theta m/2$ in absolute value. The population slope then falls below the target by at least $\theta\delta/\{2(d+\delta)\}$. We have no such accuracy guarantee for the chapter’s outcome forest. The two errors can offset each other. The consistency and coverage of the actual two-forest estimator remain open.

Theorem `residualSlopeFWL` identifies the normal equations behind the chapter’s Frisch–Waugh–Lovell comparison. When the two residuals come from projecting treatment and outcome onto the same controls in the same sample, their through-origin slope equals the adjusted OLS treatment coefficient, provided residual treatment variation is positive. The random-forest calculation instead solves the empirical score in equation 7. For a four-row check, let $X=(0,0,1,1)$, $D=(0,1,1,1)$, and $Y=2D+3X$. In R the adjusted coefficient and the slope from the two projections on $X$ both equal 2. Using only the two sample means as nuisance predictions gives a residual slope of 4.

Theorem `heterogeneousPLRDrift` evaluates the partialling-out score conditional on a held-out profile, allowing the conditional treatment effect to differ from the target slope. With true nuisance functions the conditional mean score is the treatment variance times the difference between the profile effect and the target. This term cancels after averaging at the variance-weighted target. Fitting both functions adds $d_e(d_l-\theta d_e)$, where the two errors are fitted minus true. Thus using the correct outcome regression alone can leave a squared propensity-error term.

With the true outcome regression, `plrAttenuation` solves the population score under a working propensity. The numerator stays fixed and the denominator increases by the propensity mean squared error. Integrating over both binary covariates and every rounded covariate value in the chapter gives treatment share 0.6551006. Replacing the true propensity by that constant moves the population coefficient from 0.2101909 to 0.1989053.

For binary treatment, heterogeneousPLR derives the population partialling-out coefficient directly from the two arm means and the propensity. With positive average residual treatment variance, the unique coefficient is the mean conditional contrast weighted by the conditional variance of treatment. Theorem `roundedGridEndpointWeights` verifies the weights used in the R benchmark. Each interval of the original uniform draw splits equally at its midpoint. Adding adjacent half-interval contributions gives full weight at each interior grid point and half weight at each boundary. Summing over the simulation’s rounded uniform covariates, with half the interior probability at each endpoint, gives an ATE of 0.20278533 and a partially linear target of 0.21019094. Theorem `plrTargetGap` explains the 0.74 percentage-point difference. Write τ for the conditional effect and w for p(1 − p), where p is the conditional treatment probability. The partially linear target minus the ATE equals $\operatorname{Cov}(w,\tau)/E[w]$. Thus the targets agree whenever the effect and the weight have zero covariance, even if treatment effects vary. In this simulation, profiles where treatment assignment has greater conditional variance receive more weight and have larger effects on average.

### DoubleML interactive regression

The R chunk `doubleml-irm` estimates the ATE $E[m_1(X)-m_0(X)]$, where $m_a(X)=E[Y\mid A=a,X]$. The pooled estimate was 0.18111321 with standard error 0.03379248. We prove the interval result under prediction rate assumptions. We also prove that the chapter’s fixed treatment forest cannot satisfy one of them, even after clipping.

Let $q_i$ be the fitted probability of treatment and let $f_i$ and $g_i$ estimate the conditional means for controls and treated subjects. Each prediction uses the training sample outside subject $i$’s fold. Put $c_i=\max\{\delta,\min(q_i,1-\delta)\}$. The chapter uses $\delta=0.01$. We keep every observation. By [`rowFormula`](oracle-clt/ProfileInference/IRMScore.lean), the intercept of the fitted score is

$$
B_i=g_i-f_i+\frac{A_i(Y_i-g_i)}{c_i}
            -\frac{(1-A_i)(Y_i-f_i)}{1-c_i}.
$$

The slope is $-1$ for every subject. The unique solution of the pooled equation is $\widehat\theta=\bar B$. The mean fitted score is zero. Thus the variance and standard error use

$$
\widehat v=\frac1n\sum_{i=1}^n (B_i-\bar B)^2,
\qquad
\widehat{\mathrm{se}}=\sqrt{\widehat v/n}.
$$

We take independent, identically distributed subjects, one fixed partition with a fixed number of folds, binary treatment, and both outcomes and predictions in $[0,1]$. Suppose $\delta\le e(X)\le 1-\delta$ for the true propensity $e$. For $c$ formed from a raw prediction $q$, [`clipGain`](oracle-clt/ProfileInference/IRMClip.lean) proves

$$
(e-c)^2+(q-c)^2\le (e-q)^2.
$$

Clipping can only reduce the squared error under this overlap condition. Clipping $1-q$ gives $1-c$. [Both arm regressions](oracle-clt/ProfileInference/IRMLearner.lean) therefore use the same treatment fit. In each fold let $r_e,r_0,r_1$ denote the conditional root mean squared errors of the raw propensity and the two outcome predictions on a fresh subject. We require each error to tend to zero in probability and

$$
\sqrt n\,r_e r_0\to_P 0,
\qquad
\sqrt n\,r_e r_1\to_P 0.
$$

Under these conditions [`doubleMLIRM`](oracle-clt/ProfileInference/IRMInterval.lean) gives a normal limit for $\sqrt n(\widehat\theta-\theta)$. Its variance is the variance of $B$ evaluated at the true regressions. The estimator attains the [local efficiency bound](#efficiency-under-local-alternatives), and $\widehat v$ consistently estimates that variance. Positive variance gives the usual two-sided normal interval.

What happens if we keep 500 trees of depth at most five as the sample grows? On the [rounded grid](#fixed-forests-and-prediction-rates), the average of class-one leaf probabilities has the same rectangle bound as a regression forest. Theorem [`designOverlap`](oracle-clt/ProfileInference/IRMGrid.lean) bounds the true propensity between 0.02 and 0.98 over the full support of the simulation. At a corner with raw error at least $\varepsilon$, clipping at 0.01 either preserves that error or leaves absolute error at least 0.01. Each corner has mass $1/80{,}000{,}000$. Hence the clipped treatment MSE is at least $\min(\varepsilon,0.01)^2/80{,}000{,}000$ for the fixed positive $\varepsilon$ from the grid proof. [`noClippedRates`](oracle-clt/ProfileInference/IRMForest.lean) and `noIRMRates` rule out the required treatment consistency after and before clipping. Whether the fitted ATE is consistent and whether its interval has nominal coverage remain open.

The [R replay](output/chapter8-doubleml-irm.md) matched the cached scores exactly and gave a 95% interval of $[0.11488117,0.24734524]$. The fitted propensities ranged from 0.1723 to 0.8892. Clipping changed none of them. We reconstructed every held-out prediction from the 2,500 treatment trees to within $1.4\times10^{-15}$. In a separate check we supplied probabilities on both sides of the cutoffs. Clipping changed 571 values. Our scores agreed exactly with DoubleML’s for all 1,000 rows. [R source](report/chapter8-doubleml-irm.Rmd).

## Chapter 9. Heterogeneous effects

Chapter 9 compares forest split importance to a linear projection. For two identical covariates, `duplicateProjectionFeature` proves that transferring any amount between their coefficients leaves all predictions and the weighted projection loss unchanged. Thus individual slopes are unidentified. The revised chapter also reconstructs the published importance scores from split frequencies at each of the first four depths using the package’s inverse-squared depth weights.

For the best linear projection in equation 5, `effectProjectionLoss` verifies that replacing the true conditional effect by a score preserves the loss difference between any two coefficient vectors if the score error is orthogonal to the features, including the intercept. This establishes the target for finite weighted distributions. The [inference result](#best-linear-projection-and-hc3-inference) below allows continuous covariates and unbounded outcomes.

[Lean source](CausalEconometricsLean/HeterogeneousEffects.lean). In equation 3 multiply the R-learner loss by the square of residual treatment. When residual treatment is nonzero the weight cancels the denominator as in pseudoLoss. In excessRisk with true nuisance functions and orthogonal residuals in a finite conditional distribution we get the squared error in the effect times residual treatment variation for the excess loss. With positive variation we have only one minimizer. In the policy example we can afford to pay 2 if 1 + 2x exceeds 2. This means x greater than one half in policyThreshold. We haven’t verified the numerical forest fits.

Theorem `fittedRTargetGap` gives the R-learner target at one profile when both nuisance predictions are held fixed. Let $p$ be the true treatment probability, $\delta$ the fitted probability minus $p$, $\eta$ the fitted outcome mean minus its true value, and $\tau$ the conditional effect under the identifying assumptions. Under overlap the fitted population target minus $\tau$ is $\delta(\eta-\delta\tau)/[p(1-p)+\delta^2]$. With the correct propensity this gap is zero. With only the outcome mean correct, the target is attenuated toward zero by the factor $p(1-p)/[p(1-p)+\delta^2]$. This calculation concerns the population loss conditional on the fitted nuisances.

I checked the crossed weights for the X-learner in the R program. With fitted propensity q multiply the error in predicting the treated mean by q. Subtract 1 − q times the error for controls. We also have the errors in the two second-stage predictions. See xLearnerError. To minimize mean squared error without restricting the weight, in xLearnerBlendRisk we need the mean squared errors of both estimates and their cross moment. This needn’t give q.

In equation 4 fix a covariate stratum in the finite case and hold the nuisance predictions fixed. In the second regression for the DR-learner we minimize population squared error at the mean of the pseudo-outcome. Move away from the mean and we lose the square of the distance we moved. Under our identifying assumptions we get the conditional effect if we get the propensity right after clipping or get both outcome means right. In drLearnerRisk we give the product bias when both models are wrong.

Theorem `thresholdPolicyRegret` connects effect prediction to the chapter’s treatment decision. Suppose we treat when the predicted effect exceeds the cost. A wrong decision loses the distance between the true effect and the cost. Whenever the prediction crosses that threshold in the wrong direction, its absolute error is at least that large. Thus mean absolute prediction error bounds the mean loss in net value for this rule, including on a weighted sample. The depth-two tree uses estimated action scores and can choose a different rule.

The two fitted trees can also be compared directly on the same evaluation rows. Theorem `pairedPolicyDispersion` verifies that only disagreements contribute to the uncentered sum of squared score differences. The mean and standard error still use all rows. The cached depth-one and depth-two trees disagreed on 316 of 2,500 recommendations. The depth-one tree’s estimated net value exceeded the depth-two tree’s by 0.03085 outcome units, with paired standard error 0.01484. Ignoring the pairing gives 0.04353. These are descriptive score comparisons because the forest supplying the scores used the full sample. We [repeat the split before fitting the forest](#a-split-before-fitting-the-forest) below.

For the fitted policy trees, `uniformControlLeafGain` integrates the net benefit of withholding treatment over an arbitrary interval of the first covariate. Multiplying by the widths of the other independent uniform covariates gives the contribution of a rectangular control leaf. Summing over leaves in the fitted tree objects gives population gains of 0.24979 for depth one and 0.23519 for depth two.

How much better can we do than treating everybody? Take the first covariate to be uniform and treat if it exceeds c. In thresholdValue we gain exactly 0.25 in the population if we use one half for c. Move c away from one half and we lose the square of the distance we moved it. The printed depth-two tree splits on the independent uniform fifth covariate at 0.214746, then uses cutoffs 0.393738 and 0.625578. Averaging the two branch gains by their population probabilities gives 0.23519 for that fitted rule, using the printed precision. Its held-out score estimate in the book is 0.212.

Suppose I predict twice the true effect for everybody in our uniform example. I get a Pearson correlation of one and a mean squared error of 13/3. What does the correlation we report for the six learners miss? In effectPredictionMSE we write the mean squared error as the squared mean bias plus the squared difference in standard deviations plus twice the product of the standard deviations times one minus the correlation. Only the last term has to go to zero as we get perfect correlation with fixed standard deviations.

For an independent prediction check, we refitted the six learners using the chapter’s seeds and training data. With seed 20261210 we drew 5,000 new profiles from the same five independent uniform covariates. The true effect was 1 + 2x1. The X-learner had the smallest mean squared error (0.01054), followed by the causal forest (0.01129), S-learner (0.01639), T-learner (0.01797), DR-learner (0.02788) and R-learner (0.02931). The X-learner’s test correlation was 0.98496 and its mean prediction error was −0.00034. These results describe one training sample.

For the GATES example, oracleQuintileMean gives the population benchmark when groups are sorted by the true conditional effect. With a uniform first covariate and effect 1 + 2x, the five means are 1.2, 1.6, 2.0, 2.4 and 2.8. The top-to-bottom difference is 1.6. Theorem `oracleGroupUpper` shows that this is also the largest possible population gap between two groups each containing one fifth of the population. Selecting the largest true effects maximizes the top-group mean. Applying the same argument to the negative effect minimizes the bottom-group mean. Ties may be split to attain the required group size. The bound concerns true group means. Sampling error in estimated means can produce a larger observed gap. The book’s estimated difference of 1.547 uses groups sorted by forest predictions. Using the known effects of the same 5,000 simulated people gives a gap of 1.60961 under the true ranking and 1.57828 under the forest ranking. The ranking reduces the gap by 0.03133, and estimating the group effects reduces it by another 0.03147 on this draw. Book commit `3647945` includes the reproducible calculation. We derive [intervals for these population means and their difference](#gates-with-estimated-rankings) below.

The panel example’s `withinFirmEffectNumerator` shows how centering a heterogeneous treatment contribution changes its regression weight. Each treated period enters the numerator with the untreated fraction of its firm as weight. The denominator follows by setting every effect to one. In the seeded panel, 34 of 200 firms never switch treatment and the weighted effect is 0.59010, compared with an unweighted average of 0.56585. This comparison uses the known simulated treatment contribution and a single linear within-firm slope. We derive the [population target of the panel score](#what-does-the-panel-forest-estimate) below.

Theorem `treeOracleGainBound` checks the recursive population-value calculation for an axis-aligned policy tree of any finite depth under the chapter's independent uniform covariates. In a leaf, `leafOracleGainBound` bounds the gain from its chosen action by integrating the positive part of $1-2x_1$. Splitting on the effect covariate divides the integral into adjacent intervals. Splitting on any other covariate divides the leaf volume. Thus every tree is bounded by the gain of the rule that withholds treatment below $x_1=1/2$, even if some leaves cross that threshold.

### Best linear projection and HC3 inference

For Chapter 9, equation 5, [`bestLinearProjection`](oracle-clt/ProfileInference/BLPInterval.lean) proves that the population projection is unique and gives a normal limit, a consistent HC3 variance estimate and interval coverage for each coefficient. We use independent, identically distributed subjects with equal weights. The fitted scores may share training observations. The interval result requires two conditions on their errors.

Let $Z$ contain an intercept and a fixed number of covariates bounded in absolute value by one. Let $S$ be a square-integrable oracle score and $\tau$ the square-integrable conditional effect. Suppose $G=E[ZZ']$ is invertible and

$$
E[Z(\tau-S)]=0, \qquad E[Z(S-Z'\beta)]=0.
$$

The first condition gives the same projection for the effect and score. The second is the population normal equation. By [`excess`](oracle-clt/ProfileInference/BLPTarget.lean), changing the coefficients from $\beta$ to $b$ raises the population squared loss for the effect by $E[(Z'(b-\beta))^2]$. This is positive for every $b\ne\beta$.

The chapter regresses the out-of-bag scores from `grf` on all five covariates and an intercept. With predicted effect $a$, propensity $q$ and overall outcome mean $m$, the score is

$$
F=a+\frac{D-q}{q(1-q)}\{Y-m-a(D-q)\}.
$$

For binary treatment and $0<q<1$, [`forestAIPW`](oracle-clt/ProfileInference/BLPForest.lean) gives exactly the augmented score with arm means $m-qa$ and $m+(1-q)a$. Write $\Delta_i=F_i-S_i$. The two [score conditions](oracle-clt/ProfileInference/BLPModel.lean) are

$$
\frac{1}{\sqrt n}\sum_i Z_i\Delta_i\to_P 0,
\qquad
\frac1n\sum_i \Delta_i^2\to_P 0.
$$

The first controls the change in the coefficients on the scale of their sampling error. The second controls the fitted residuals. Neither condition assumes independence across fitted scores.

Let $\widehat G=n^{-1}\sum_i Z_i Z_i'$ and $R_i=S_i-Z_i'\beta$. The [sample Gram matrix](oracle-clt/ProfileInference/BLPGram.lean) is eventually invertible almost surely. On every full-rank sample the [exact decomposition](oracle-clt/ProfileInference/BLPFit.lean) is

$$
\begin{aligned}
\sqrt n(\widehat\beta-\beta)
&= G^{-1}\frac{\sum_i Z_i R_i}{\sqrt n} \\
&\quad +(\widehat G^{-1}-G^{-1})\frac{\sum_i Z_i R_i}{\sqrt n}
+\widehat G^{-1}\frac{\sum_i Z_i\Delta_i}{\sqrt n}.
\end{aligned}
$$

The last two terms vanish in probability. By [`normalLimit`](oracle-clt/ProfileInference/BLPLimit.lean), the limit for coordinate $j$ is centered normal with variance $v_j=\operatorname{Var}[(G^{-1}Z)_j R]$.

Write $h_i=Z_i'\widehat G^{-1}Z_i/n$. The fitted HC3 influence row and standard error are

$$
H_{ij}=(\widehat G^{-1}Z_i)_j\frac{F_i-Z_i'\widehat\beta}{1-h_i},
\qquad
\widehat{\mathrm{se}}_j=\frac{\sqrt{\sum_i H_{ij}^2}}{n}.
$$

Bounded covariates give a [uniform leverage bound](oracle-clt/ProfileInference/BLPLeverage.lean) that tends to zero. We [bound the squared error](oracle-clt/ProfileInference/BLPRows.lean) of the HC3 rows and prove that [their mean square](oracle-clt/ProfileInference/BLPVariance.lean) converges in probability to $v_j$. For $v_j>0$ the studentized statistic tends to a standard normal. The theorem uses a fixed normal cutoff. The R table uses a $t$ reference with 4,994 residual degrees of freedom.

### The five uniform covariates

We use the book’s 5,000 independent draws of five independent uniform covariates on $[0,1]$. Treatment has probability $p=\operatorname{logit}^{-1}(-0.3+1.5X_2)$. The untreated outcome is $0.5X_2+\varepsilon$ with independent standard normal noise. Treatment adds $1+2X_1$. Substituting the generating regressions gives the oracle score

$$
S=1+2X_1+u,\qquad u=\frac{D-p}{p(1-p)}\varepsilon.
$$

We supply the covariate moments and assume that $u$ is square-integrable and orthogonal to the six columns. Lean [inverts the population matrix](oracle-clt/ProfileInference/BLPForest.lean) and [specializes the projection theorem](oracle-clt/ProfileInference/BLPExample.lean) to $(1,2,0,0,0,0)$. The influence row for the first slope is $(12X_1-6)u$. Using the oracle score directly satisfies both score conditions at every sample size.

The [R reconstruction](output/chapter9-blp.md) matched all six cached coefficients and HC3 standard errors to within $3\times10^{-14}$. The largest leverage was 0.00280. The first slope was 1.99680 using the oracle scores and 2.01885 using the forest scores. The fitted standard error was 0.10475. Integrating the oracle variance over the population gives 0.10298 at this sample size.

On this draw the mean squared score change was 0.10046. The scaled cross-moment with $X_1$ was 0.13553. The next section examines how the fitted scores depend on other observations. [R source](report/chapter9-blp.Rmd).

### Stability of out-of-bag scores

Does leaving a subject out of a tree exclude that subject’s outcome from the fitted effect? In the Chapter 9 example, changing $Y_i$ changed the out-of-bag effect prediction for subject $i$. The first-stage regressions explain how this can happen. The R function `grf::causal_forest` first computes out-of-bag predictions of outcome and treatment for every row. It trains the causal forest on the centered responses. A tree can exclude $i$ and still use a response for $j$ that was centered using $Y_i$.

I tried this for the first six people out of the 5,000 in the [simulation above](#the-five-uniform-covariates). I added one to the outcome for the first person and fitted the forest again with seed 16. I went back to the original data and did the same for the second person and so on. Each time the person’s own first-stage predictions stayed the same. But the estimated effect for that person changed all six times, by as much as 0.05165 in absolute value. What if we fix the first-stage predictions for everybody? Then I got zero all six times for the change. The [R results](output/chapter9-oob.md) give both calculations. See the [R source](report/chapter9-oob.Rmd) to repeat them.

At fixed propensity $q$ and overall outcome prediction $m$, [`scoreChange`](oracle-clt/ProfileInference/OOBForest.lean) separates the direct effect of changing $Y$ by $r$ from the effect of moving the fitted CATE from $a$ to $b$.

$$
F(D,Y+r,q,m,b)-F(D,Y,q,m,a)
=\frac{D-q}{q(1-q)}r
+\frac{(2q-1)(D-q)}{q(1-q)}(b-a).
$$

The second term vanishes at $q=1/2$. Its largest absolute value in the six refits was 0.02463.

### When stability gives valid projection intervals

Theorem [`stableProjection`](oracle-clt/ProfileInference/OOBInterval.lean) derives the [projection and HC3 inference result](#best-linear-projection-and-hc3-inference) from conditions on fits that omit one or two records. We retain the population, sampling and moment assumptions above. We fix the random seed. We allow the reported scores to depend on the full sample.

Let $U_i$ be one subject’s record and let $S_i$ be its oracle score. Write $F_i$ for the reported score. Construct a reference score $F_i^\circ$ by excluding subject $i$ throughout training, then evaluating the score on $U_i$. Write $D_i^\circ=F_i^\circ-S_i$ for its error. Use $D_i^{(-j)}$ for the corresponding error when training also excludes $j$. Both errors use the same evaluation record $U_i$. We assume measurable rules, finite training sets and square-integrable reference errors, both for fixed training samples and over the full draw.

The first condition combines prediction error with the change caused by excluding another subject. We require

$$
B_n=\frac1n\sum_i E[(D_i^\circ)^2]
+\frac1n\sum_{i\ne j}E[(D_i^\circ-D_i^{(-j)})^2]\longrightarrow 0.
$$

The second sum runs over ordered pairs. Its divisor is $n$. For example, if the two expected squares are uniformly bounded by $r_n$ and $d_n$, [`rateOfUniform`](oracle-clt/ProfileInference/OOBInterval.lean) shows that $r_n\to0$ and $n d_n\to0$ suffice. The sum condition also allows some observations to have larger effects on the fits.

To see why the squared changes enter, fix a projection column $Z_k$. Center $Z_{ik}D_i^\circ$ by subtracting its mean over a fresh evaluation record with the training data held fixed. Call the result $C_i$. Define $C_i^{(-j)}$ by centering the corresponding two-record exclusion in the same way. [Independence of the evaluation record](oracle-clt/ProfileInference/OOBBlock.lean) makes the centered error orthogonal to every square-integrable function of any finite set of other records. For $i\ne j$ this gives

$$
E[C_i C_j]=E[(C_i-C_i^{(-j)})(C_j-C_j^{(-i)})].
$$

In the expansion on the right, the other three expectations vanish. [`pairBound`](oracle-clt/ProfileInference/OOBPair.lean) bounds the product by half the sum of the two squared changes. Centering and [multiplying by a column bounded by one](oracle-clt/ProfileInference/OOBStable.lean) cannot increase the mean square. Summing the diagonal and the pairs yields the [finite-sample bound](oracle-clt/ProfileInference/OOBMoment.lean)

$$
E\left[\left(\frac{1}{\sqrt n}\sum_i C_i\right)^2\right]\le B_n.
$$

The second condition controls what we subtracted. Let $b_{ik}$ denote the mean of $Z_{ik}D_i^\circ$ over the fresh subject. For each column we require $n^{-1/2}\sum_i E|b_{ik}|\to0$. Together with the moment bound, this [controls the scaled sum](oracle-clt/ProfileInference/OOBLimit.lean) of the reference errors times each column.

For the binary forest score, write $y_0$ for the true control mean and $p$ for the true propensity. Evaluating both treatment arms with fitted $q,m,a$ gives conditional bias $(p-q)H$, where

$$
H=\frac{(y_0+p\tau-m)+(q-p)\tau+(2q-1)(a-\tau)}{q(1-q)}.
$$

Given this conditional mean identity, [`biasOfProduct`](oracle-clt/ProfileInference/OOBDrift.lean) bounds each absolute drift by the product of the root mean squares of $p-q$ and $H$ on a fresh subject. It suffices that the expected products, summed over subjects and divided by $\sqrt n$, tend to zero. Small fitted treatment probabilities matter through the denominator of $H$.

Finally we require $n^{-1/2}\sum_i|F_i-F_i^\circ|\to_P0$. If the estimator excludes each subject throughout training, we can take the reported score itself as the reference. For other fits the same quantity controls the scaled change in every projection moment. Its square bounds $n^{-1}\sum_i(F_i-F_i^\circ)^2$. Theorem [`Stable.approx`](oracle-clt/ProfileInference/OOBTransfer.lean) therefore gives both score conditions used by the HC3 proof.

In the R check we replaced subject $i$’s outcome and treatment by zero during training, retaining its covariates as the query. We evaluated the score at the original outcome and treatment. To exclude a second subject we replaced that subject’s entire training record by constants. The six comparisons illustrate the changes in the theorem. They do not verify the rates for `grf`. Coverage of the chapter’s fitted forest intervals remains open.

### GATES with estimated rankings

Chapter 9 sorts subjects by predicted treatment effect and estimates an average treatment effect in each quintile. How much uncertainty comes from estimating the cutoffs? We study groups defined by **population quantiles of the true effect** $\tau$. This target differs from the mean effect among people selected by a particular trained forest.

Let $I_i$ indicate that subject $i$ falls below a population cutoff $c$ with cumulative share $p$. Let $J_i$ indicate membership under the estimated ranking and cutoff $\hat c$. Write $S_i$ for the oracle augmented score and $F_i$ for the fitted score. We use independent subjects, a square-integrable oracle score and $E[IS]=E[I\tau]$ at each boundary. For the cumulative total per subject, [the two rows](oracle-clt/ProfileInference/GatesModel.lean) are

$$
T_i=I_i S_i+c(p-I_i),\qquad
\widehat T_i=J_i F_i+\hat c(\bar J-J_i).
$$

The adjustment averages to zero in the fitted sample. It changes the variance estimate. We difference adjacent cumulative totals and [divide by the observed group share](oracle-clt/ProfileInference/GatesRatio.lean) to estimate the group mean. For its standard error we take the sample standard deviation of the differenced fitted rows, divided by the population group share and $\sqrt n$.

Theorem [`gates`](oracle-clt/ProfileInference/GatesInterval.lean) gives the normal limit, consistency of the variance estimate and limiting Wald coverage for positive variance. [`pairedGates`](oracle-clt/ProfileInference/GatesInterval.lean) also proves covariance consistency and gives the interval for a difference of two groups. We subtract their rows subject by subject before computing the standard deviation.

#### When does sorting preserve the limit?

Suppose the cumulative count differs from $np$ by at most one. Then $\sqrt n(\bar J-p)\to_P0$. This weaker condition suffices even with split ties. Suppose also that all fitted effects are within $r_n$ of their true values with probability tending to one. We require

$$
r_n\to0,\qquad \sqrt n\,r_n\to\infty,\qquad \sqrt n\,r_n^2\to0.
$$

For example, take $r_n=n^{-1/3}$ for positive $n$. At an interior cutoff the proof uses two local bounds. The distribution function at $c-6r_n$ and $c+6r_n$ must lie at least $2r_n$ below and above $p$, respectively. The mass within $8r_n$ must be at most $16r_n$. Both bounds hold eventually for the chapter’s uniform effect on $[1,3]$.

[Concentration of the two empirical counts](oracle-clt/ProfileInference/GatesCount.lean) puts the [estimated cutoff](oracle-clt/ProfileInference/GatesOrder.lean) within $7r_n$ of $c$ with probability tending to one. [`localized`](oracle-clt/ProfileInference/GatesRank.lean) then puts every changed membership within $8r_n$ of $c$. The endpoint cumulative groups are empty and full. We can fix their cutoffs at 1 and 3 because the corresponding adjustments vanish identically.

The [signal error](oracle-clt/ProfileInference/GatesBand.lean) is $(J_i-I_i)(\tau_i-c)$. Its average absolute value times $\sqrt n$ tends to zero in probability. For the [noise error](oracle-clt/ProfileInference/GatesNoise.lean) $N_i=(J_i-I_i)(S_i-\tau_i)$ we require $E[N_iN_j]=0$ for distinct subjects and $E[N_i^2]\le V E[(J_i-I_i)^2]$ for a common finite $V$. Finally, for $d_i=J_i(F_i-S_i)$ we require

$$
n^{-1/2}\sum_i d_i\to_P0,\qquad n^{-1}\sum_i d_i^2\to_P0.
$$

These conditions yield the [cumulative expansion](oracle-clt/ProfileInference/GatesLimit.lean). The more general proof accepts a shrinking band with mass tending to zero and the product of width and mass negligible on the root-$n$ scale. The out-of-bag label alone establishes neither the prediction rates nor the noise conditions.

#### How much variance do the cutoffs add?

Consider a group between shares $a<b$, with effect cutoffs $c_a,c_b$ and group mean $\theta$. Write $u=(c_a-\theta)/(b-a)$ and $v=(\theta-c_b)/(b-a)$. The influence row for fixed membership is $(I_b-I_a)(S-\theta)/(b-a)$. Estimating the boundaries adds $u(I_a-a)+v(I_b-b)$. This term is constant within the group and the fixed row integrates to zero there. Their covariance vanishes. Theorem [`varianceGap`](oracle-clt/ProfileInference/GatesVariance.lean) gives the added variance on the $\sqrt n$ scale.

$$
u^2a(1-a)+v^2b(1-b)+2uv\,a(1-b).
$$

In the uniform example both coefficients equal $-1$. The five additions are $0.16,0.64,0.80,0.64,0.16$. For the extreme groups [`extremeGap`](oracle-clt/ProfileInference/GatesGap.lean) proves that the extra variance of the difference is $0.24$. The boundary term in the difference is the negative of the centered indicator for membership in the middle three groups.

How much difference does estimating the cutoffs make? I drew 6,000 samples of 5,000 people from the [chapter design](#the-five-uniform-covariates). In each I ranked people by the true effect and estimated the cutoffs again. Take the middle fifth. With the oracle augmented score the nominal 95% interval covered in 94.52% of the samples before adjustment and 95.03% after. Now use the true effect itself for the score. Coverage went from 41.10% to 94.60%. The cutoffs vary just as much as before. We took out the noise in the outcome so the cutoffs now account for more of the variation.

The [R replay](output/chapter9-gates.md) reproduced all five estimates, standard errors and interval endpoints from the chapter’s `clan` table. For the fitted forest, the top minus bottom estimate was 1.54681. The paired formula gives a standard error of 0.09709. Its coverage for this forest remains open. [R source](report/chapter9-gates.Rmd).

### Independent evaluation of policies and rankings

In Chapter 9 we split after fitting the policy forest. For GATES we suggested learning the ranking on other data. Try splitting before training. Fix the two rules, ranking cutoffs and score fits and draw independent observations to evaluate the rules. We want the population performance of the particular rules we trained.

#### What does a frozen score estimate?

For arm $j$, let $D_j$ indicate assignment, let $p_j$ be its conditional probability and let $m_j$ be its conditional outcome mean. With fitted inverse probability weight $w_j$ and fitted mean $f_j$, the arm score and its conditional bias are

$$
\Gamma_j=f_j+w_jD_j(Y-f_j),\qquad
b_j=(1-p_jw_j)(f_j-m_j).
$$

Theorem [`weightedMean`](oracle-clt/ProfileInference/HoldoutBias.lean) proves the identity after multiplying by any measurable profile weight bounded in absolute value by one and integrating. We use the [assignment and outcome moment conditions](oracle-clt/ProfileInference/HoldoutArm.lean), bounded fitted weights and finite second moments for the outcome and regressions. We allow the outcome to be unbounded.

Let $S=\Gamma_1-\Gamma_0$. The score targets $m_1-m_0+b_1-b_0$. For each arm, a correct inverse probability weight or a correct conditional mean sets its bias to zero. [`identified` and `binaryScore`](oracle-clt/ProfileInference/HoldoutScore.lean) give this result and the connection to the binary forest score. The usual causal interpretation of the outcome contrast requires consistency, conditional exchangeability and overlap.

#### Two policies on the same subjects

Write $A$ and $B$ for two treatment indicators and $c$ for the treatment cost. We estimate the net value of $A$ relative to $B$ with the mean of

$$
G_i=(A_i-B_i)(S_i-c).
$$

Only disagreements contribute to the sum. [`policyInterval`](oracle-clt/ProfileInference/HoldoutPolicy.lean) uses the sample standard deviation of all $n$ rows divided by $\sqrt n$. With positive variance it proves consistency of the scale, a standard normal limit for the studentized mean and limiting coverage for every fixed nonnegative cutoff. Setting $B=1$ recovers the book’s comparison with treating everyone.

The difference between the score mean and the intended value is $E[(A-B)(b_1-b_0)]$. Errors can cancel in this average. If the difference is nonzero and fixed, [`missedTarget`](oracle-clt/ProfileInference/HoldoutCoverage.lean) proves that coverage of the intended value tends to zero. Splitting the data leaves this bias intact.

We can also average coverage over training samples. Theorem [`policyCoverage`](oracle-clt/ProfileInference/HoldoutCoverage.lean) uses the product of the training and evaluation laws and jointly measurable scores and targets. We hold the training law fixed as $n$ grows. A training draw with the right target and positive variance contributes the nominal normal probability. A draw with the right target and [zero variance](oracle-clt/ProfileInference/HoldoutZero.lean) contributes one. A draw with a biased target contributes zero. We integrate these probabilities over training draws. The target can vary with the fitted policies.

#### Frozen ranking groups

Let $I_i$ indicate membership in a bin defined by the training sample. The evaluation count is random. The estimator and its fitted influence row are

$$
\hat\theta=\frac{\sum_i I_i S_i}{\sum_i I_i},
\qquad
\hat H_i=\frac{I_i(S_i-\hat\theta)}{\bar I}.
$$

For positive population mass the [ratio expansion](oracle-clt/ProfileInference/HoldoutGroup.lean) gives the population row by replacing $\hat\theta$ and $\bar I$ by their limits. [`rankingInterval`](oracle-clt/ProfileInference/HoldoutInterval.lean) proves covariance consistency and gives the interval for a difference using the paired rows. For disjoint groups the covariance is zero. The cutoffs stay fixed throughout evaluation, so we have no estimated boundary term. The previous section reestimated the cutoffs in the evaluation sample and targeted the true effect quantiles.

Theorem [`trainedRanking`](oracle-clt/ProfileInference/HoldoutRanking.lean) averages coverage over the fixed training law with jointly measurable membership and score functions. It requires both masses and the contrast variance to be positive almost surely. It uses the [conditional coverage calculation](oracle-clt/ProfileInference/HoldoutTraining.lean) for the trained groups.

#### A split before fitting the forest

We checked the intervals in the [chapter simulation](#the-five-uniform-covariates). We retained the original split of 2,500 training and 2,500 evaluation subjects. We refitted the forest, both trees and the ranking cutoffs on the training half alone. For evaluation we used the generating propensity and trained two linear outcome regressions that omitted $X_1$. We integrated over the control leaves to obtain the population gains.

| Policy comparison | Population gain | Estimate | Paired SE |
|---|---:|---:|---:|
| Depth one vs. treat all | 0.24165 | 0.25478 | 0.02812 |
| Depth two vs. treat all | 0.23515 | 0.21935 | 0.03210 |
| Depth one vs. depth two | 0.00650 | 0.03543 | 0.01568 |

The two trees disagreed on 419 subjects. For their difference the 95% interval was $[0.00470,0.06616]$. Keeping the training fits fixed, we drew 5,000 independent evaluation samples of 2,500 subjects each. Coverage was 95.24% with Monte Carlo standard error 0.30 percentage points. Ignoring the covariance raised the mean standard error from 0.01756 to 0.04410. All 5,000 of those wider intervals covered the target.

We also used a working propensity of one half on the same evaluation draws. The depth-one gain was biased upward by 0.05861. Its coverage fell from 95.54% to 45.24%. The depth-two gain had a similar bias of 0.06026. Subtracting the two gains left a bias of only $-0.00165$. Coverage for the difference was still 95.28% at this sample size. The limit is zero if we keep these biased fits fixed as the evaluation sample grows.

With our fixed cutoffs we got 527 people in the bottom bin and 505 in the top bin in the evaluation sample. Going from bottom to top we estimated a difference of 1.617455 with standard error 0.140122. Applying the same rule to 100,000 new profiles and averaging the true effects I got 1.592845 with Monte Carlo standard error 0.00127.

[Reproducible R source](report/chapter9-holdout.Rmd) and [results](output/chapter9-holdout.md). The original all-row forest comparison remains descriptive.

### What does the panel forest estimate?

In Chapter 9, the population ATE is $0.5$. The raw conditional outcome contrast averages to about $1.49931$. After demeaning, the population regression slope averages to $0.5$, but its dependence on the measured covariate changes. We derive these targets for the population moments behind the scores. The fitted forest has additional estimation error.

Each of 200 independent firms contributes five observations. Let $B,A,U_t,\varepsilon_t$ be independent standard normals, with $B$ and $A$ shared within a firm. The firm intercept is $\alpha=1.5A$. Conditional on the firm variables, treatment draws are independent Bernoulli with common probability $p$. The chapter uses

$$
\begin{aligned}
X_t&=B+0.3U_t, & p&=\operatorname{logit}^{-1}(0.3B+0.5\alpha),\\
\tau_t&=0.5+X_t, & Y_t&=\alpha+X_t+W_t\tau_t+\varepsilon_t.
\end{aligned}
$$

#### Why clustering leaves the bias

Let $e(x)=E[p\mid X_t=x]$. Theorem [`rawContrast`](oracle-clt/ProfileInference/PanelBias.lean) gives

$$
\begin{aligned}
&E[Y_t\mid W_t=1,X_t=x]-E[Y_t\mid W_t=0,X_t=x]\\
&\qquad=0.5+x+\frac{E[\alpha p\mid X_t=x]}{e(x)(1-e(x))}.
\end{aligned}
$$

The numerator of the last term is strictly positive. Fix $B$ and pair each positive intercept with its negative. The positive intercept has higher treatment probability. The [reflection proof](oracle-clt/ProfileInference/PanelRaw.lean) works for any remaining distribution of $B$ given $x$ because the independent intercept retains its centered Gaussian law. Clustering leaves this selection term in place. Numerical integration gives the population average of $1.49931$.

#### The slope after demeaning

Write $r_t=X_t-\bar X$, $D_t=W_t-\bar W$ and $R_t=Y_t-\bar Y$. First hold the intercept and all $T$ covariates fixed. With $k=p(1-p)$, the [assignment moments](oracle-clt/ProfileInference/PanelAssignment.lean) give $E[D_tW_s]=k(1\{t=s\}-1/T)$. Thus for $T>1$ and $0<p<1$,

$$
E[D_t^2]=k(1-1/T),\qquad
\frac{E[D_tR_t]}{E[D_t^2]}
=\bar\tau+\frac{T-2}{T-1}(\tau_t-\bar\tau).
$$

[`Assignment.outcome`](oracle-clt/ProfileInference/PanelMoment.lean) proves the cross moment. Subtracting the firm mean removes the additive intercept. It also subtracts the average of the products $W_s\tau_s$. That second change explains the factor $(T-2)/(T-1)$.

Now condition only on the observed $r_t$. For five periods, [the Gaussian reflection](oracle-clt/ProfileInference/PanelGaussian.lean) sends $U_j$ to $U_j-2\bar U$ and preserves the joint law. Negating $B$ and $A$ at the same time leaves $r_t$ and $k$ unchanged and reverses the sign of $\bar X$. Thus $E[k\bar X\mid r_t]=0$. Also, $k$ is independent of $r_t$.

The [population moment proofs](oracle-clt/ProfileInference/PanelDesign.lean) integrate against bounded measurable functions of $r_t$. They give $E[D_t\mid r_t]=0$, $E[R_t\mid r_t]=1.5r_t$ and $E[D_t^2\mid r_t]=v=0.8E[k]$. The [local slope](oracle-clt/ProfileInference/PanelLocal.lean) and [conditional mean effect](oracle-clt/ProfileInference/PanelTarget.lean) are

$$
\beta(r)=\frac{E[D_tR_t\mid r_t=r]}{v}=0.5+0.75r,
\qquad E[\tau_t\mid r_t=r]=0.5+r.
$$

At $r=0.4$ the slope is $0.8$ and the conditional mean effect is $0.9$. Both functions average to $0.5$. [`bookATE`](oracle-clt/ProfileInference/PanelBook.lean) proves this population value for the [oracle score](oracle-clt/ProfileInference/PanelOracle.lean) under the book’s Gaussian and Bernoulli laws.

The equality can fail. In [`differentTargets`](oracle-clt/ProfileInference/PanelExample.lean) the covariate, intercept and effect all equal the firm type, either zero or one with equal probability. The two treatment probabilities are $1/2$ and $1/5$. Every demeaned covariate is zero. The within slope weights the two effects by $1/4$ and $4/25$, giving $16/41$ instead of the ATE of $1/2$.

#### The package score and its uncertainty

Demeaning makes treatment nonbinary. For working predictions $q,m,a,h$ of the treatment mean, outcome mean, local slope and treatment residual second moment, `grf` uses

$$
S=a+\frac{D-q}{h}\{R-m-a(D-q)\}.
$$

With these inputs held fixed and $h>0$, [`scoreMeanAt`](oracle-clt/ProfileInference/PanelScore.lean) gives

$$
E[S\mid r]-\beta(r)=
\frac{(a-\beta(r))(h-v)+q(m-1.5r)-a q^2}{h}.
$$

When $q=0$, either $h=v$ or $a=\beta(r)$ suffices. In the chapter sample, the oracle score averaged 0.57725 and the fitted score averaged 0.58374. The realized mean effect was 0.56585.

Take any one of the 1,000 trees in either forest we clustered by firm. If I find one row for a firm in the sample drawn for that tree I should find all five. I checked. I got either zero or five for every firm. I got the same result when I put together the estimation rows from all the leaves. In contrast I found at least one firm split in every tree of the naive forest. From the saved forests and predictions I reproduced all three estimates and standard errors. This included using the separate 500-tree fit for the variance of demeaned treatment.

| Fit | Estimate | SE by row | SE by firm |
|---|---:|---:|---:|
| Raw, unclustered | 1.71475 | 0.12535 | 0.16199 |
| Raw, clustered | 1.74648 | 0.12674 | 0.16505 |
| Demeaned, clustered | 0.58374 | 0.08175 | 0.10140 |

Each row of the table uses one score vector for both standard errors. With equal weights and five rows per firm, [`clusterSE`](oracle-clt/ProfileInference/PanelCluster.lean) reduces the clustered standard error to the sample standard deviation of the firm means divided by $\sqrt G$, where $G$ counts firms. [`clusterInterval`](oracle-clt/ProfileInference/PanelCluster.lean) proves limiting coverage for independent firms with positive finite oracle variance. For fitted firm means we require the empirical mean squared difference from their oracle versions to vanish and the average difference times $\sqrt G$ to vanish in probability.

With the population score functions I tried 6,000 new panels of 200 firms from the same distribution. How often did the interval from the raw data using firm standard errors cover? We get 95.22% for its own target. For the causal ATE we get zero. With the demeaned oracle I get 86.43% coverage of the ATE using the rows for the standard errors and 94.92% using firms. We don’t know the coverage for the fitted forests yet.

The [R check](output/chapter9-panel.md) also averages over all 32 possible treatment paths at each of the 200 observed firm profiles. All four moments agree with the formulas to within $6\times10^{-16}$. [R source](report/chapter9-panel.Rmd).

## Chapter 10. Continuous treatments

For the two-period static policies, `staticPathNoiseVariance` verifies the conditional variance contribution of the final outcome residual under inverse path-probability weighting. In the chapter design the intermediate covariate adds one unit of variance to the oracle contrast score. Integrating the remaining term over the known covariate distribution gives an oracle standard error of 0.0346 at 1,500 subjects, compared with the fitted LMTP standard error of 0.0347.

Theorem `doseDesignReproduction` verifies that outcome weights balancing every fitted feature recover the standardized conditional mean whenever that mean belongs to the outcome model. In the chapter simulation, the fixed-design mean curve differs from the population curve by the same sample covariate offset at every dose. The offset cancels for dose 6 minus dose 2. The fitted difference is 3.51, the true difference is 3.20 and the paired conditional standard deviation is 0.519.

The companion proof `doseContrastGaussian` gives the exact sampling law when we fix the observed doses and covariates in this simulation. The contrast error is a weighted sum of independent centered Gaussian outcome errors with unit variance. It is Gaussian with variance equal to the sum of the squared contrast weights. For dose 6 versus dose 2, using the rounded estimate and conditional standard deviation above gives a 95% interval of about [2.49, 4.53]. The result uses the correctly specified outcome mean and Gaussian noise of this design.

For the kernel-AIPW estimator with a least-squares outcome model, `doseLinearWeightNorm` proves that the squared prediction weights and squared residualized kernel weights add to the squared norm of the combined weights. With fixed design and independent unit-variance errors, this norm gives the conditional standard deviation. It rises from 0.033 at dose 2 to 0.517 at dose 6 and 1.331 at dose 10 in the chapter simulation.

[Lean source](CausalEconometricsLean/ContinuousTreatment.lean). For the quadratic dose-response example, quadraticSmoothing proves that a centered finite smoothing rule introduces error equal to −0.15 times its second centered moment. For equation 3, normalization gives the precise qualification for the statement about the Hájek correction. Given a positive limiting mean weight, the two limits agree if and only if that weight equals one or the limiting weighted residual is zero. This identity assumes the component limits exist. Theorem `boundaryUniformCorrection` verifies the chapter’s boundary example. At zero, a uniform kernel of half-width $0<h\leq 1$ overlaps a uniform dose on $[0,1]$ over $[0,h]$. Its weight integrates to one half. With unit residuals the normalized correction is one. For the two-period static interventions, policyMean integrates the outcome equation under the chapter’s stated means and yields 0.125 and 1.125 at the two treatment levels. For a continuous dose and finitely many baseline profiles, gpsStandardization verifies adjustment by the generalized propensity score at a fixed target dose. Within a group of profiles sharing the same positive density at that dose, the density cancels from the conditional mean. Averaging group means with their population shares therefore gives the same answer as standardizing over all baseline profiles. The proof assumes identified profile-specific outcome means. Theorem gpsConditionalStandardization extends the averaging identity to arbitrary baseline distributions, including continuous covariates. At a fixed dose, write r for the true conditional dose density and m for the profile-specific mean. Conditioning the moment density r times m and the density r on the score, taking their ratio, and averaging recovers the population mean of m. This requires positivity almost everywhere and integrability of r, m and their product. For the longitudinal modified treatment policy equation, `finitePolicyRecursion` proves that forward generation under the policy and the chapter’s backward regression give the same mean for any finite number of decisions with finite histories and doses. At each step the natural dose is drawn given the history generated under the policy, the policy changes that dose, and the assigned dose determines the distribution of the next history. This detail matters when earlier decisions change later treatment opportunities. The proof takes these transition laws as inputs. Theorem `observedPolicyStep` derives one transition from observed data at a fixed history with finitely many doses and potential next states. If natural dose is independent of each potential next state within that history, consistency identifies the next-state distribution at each assigned dose from the corresponding observed arm. Average these distributions over the natural doses, applying the policy to each. Overlap is needed only where a positive-probability natural dose is mapped. Theorem `policySupportStep` shows how overlap propagates. Suppose every current history reached by the policy also occurs under observed treatment. If each reassigned dose has positive observed probability at that history and the next-state law given history and dose is shared, every next history reached by the policy also occurs under observed treatment. This checks the support requirement separately from the assumption about the next-state law. Theorem `transportedHistoryMean` derives the shared conditional law after one reassignment in a finite response-type model. At fixed baseline covariates, suppose the first natural dose is independent of the full set of potential future responses. Pool the natural arms that the policy sends to dose b. At dose b and any given positive-probability intermediate history under b, the pooled group and the observed dose-b group have the same conditional mean for every future response function. The history must be defined the same way under that assigned dose in both groups. Theorem `fullHistoryTransport` extends the conditional-mean comparison to any finite number of decisions in the finite response-type model. Fix a complete history of assigned doses and covariates that occurs under both processes. The proof assumes that each assigned-dose probability depends only on the recorded past and that a response type’s compatibility with the recorded covariates is the same under both processes. Its history likelihood then factors into a product of dose probabilities and a compatibility indicator. The dose probabilities cancel when averaging a future response conditional on that history. This uses the sequentially randomized path factorization. Theorem `continuousDoseMoment` derives the outcome moment density for a continuously distributed dose within a baseline stratum. Assume the dose is drawn independently of the full response type in that stratum, with density r, and the observed outcome equals the potential response at the drawn dose. On any measurable dose interval with integrable marked outcome, the observed outcome total equals the integral of r(d) times the mean potential response at d. This identifies a density up to almost-everywhere equality. Recovering the value at a prespecified dose still requires a restriction on the version, such as continuity at the target. Theorem `supportedDoseIdentification` takes two integrable candidate response curves giving identical observed outcome totals over every measurable dose set. If both curves are continuous at the target and every neighborhood of that dose receives positive assignment probability, their values there must agree. This also covers an endpoint of the assigned dose range when observations approach it from only one side.

Theorem `cappedWeightLoss` checks what the 99th-percentile cap removes from the GPS weight diagnostic. With a constant outcome of one, the loss in total weight equals the sum of the excesses above the cap. On the chapter’s seeded 2,000 observations, 20 weights exceeded 4.390. The raw maximum was 12.494. Capping removed 2.67% of total weight and lowered the mean from 0.973 to 0.947. The chapter uses the GPS as a predictor when estimating the response curve, so this cap affects only the displayed diagnostic.

For the chapter’s Gaussian kernel, `gaussianDoseWeightTilt` explains why the residual correction concentrates on a few observations at high target doses. Raising the target from $d$ to $d+s$ multiplies the relative weight of two subjects with doses $x$ and $y$ by $\exp(s(x-y)/h^2)$. The density factors for those subjects stay fixed. With bandwidth 0.5, the effective count falls from 954 at dose 2 to 4.2 at dose 6. At dose 10 the largest weight share is 96.5%, and the largest observed dose is 6.39.

Theorem `doseCorrectionDeletion` quantifies how much a single observation changes the residual correction. With both nuisance fits and the mean prediction held fixed, deleting residual $r_j$ with normalized weight $w_j<1$ and renormalizing the remaining weights changes the correction $C$ by $w_j(C-r_j)/(1-w_j)$. In the chapter’s seeded sample, deleting the largest-weight residual changes the correction by $+0.0036$ at dose 2 and $-0.0997$ at dose 6. At dose 10 it moves from 0.1074 to 0.3709, a change of $+0.2635$. The magnitude depends on both the weight and the residual.

Theorem `symmetricDoseCancellation` explains a feature of the simulation. Swapping X₁ and X₂ preserves their joint distribution and each subject’s assigned dose, while reversing the sign of the baseline outcome term 0.3(X₁ − X₂). That term therefore averages to zero in every dose stratum of positive probability. The independent outcome noise also has mean zero. The unadjusted population conditional mean curve thus equals the causal curve almost everywhere. The linear fit can still miss the curvature.

For the linear fits to the quadratic outcome, `quadraticProjectionSlope` verifies the population slope. When the remaining outcome term has zero covariance with dose, the slope equals the average derivative minus 0.15 times the third central moment of dose divided by its variance. In the chapter the dose is normal with mean 2, so the third central moment is zero. The two independent baseline covariates have equal variances and enter the outcome with opposite coefficients, so their contributions to the dose–outcome covariance cancel. The slope is therefore 1.4 even though the dose-specific derivative ranges from about 2.55 to 0.08 over the observed doses. For a skewed dose distribution the third-moment correction can be nonzero. Theorem `quadraticLineError` also uses the intercept normal equation to recover the whole population line in this design. The dose has variance 1.5, so the line exceeds the true curve by $0.15[(d-2)^2-1.5]$. At dose 2 it predicts 4.175, or 0.225 too low. At dose 6 it predicts 9.775, or 2.175 too high. The discrepancies persist even with unlimited data when fitting a straight line.

In the simulation with two periods and binary treatment, suppose we fix treatment in the second period. Can the first treatment still affect the outcome? It enters the probability of the second treatment. But the intermediate covariate depends only on the baseline covariate and an innovation. So fixing the second dose cuts off the effect of the first. With general two-period histories we can weight by both inverse probabilities or do two outcome regressions working backwards. In twoPeriodRegression we get the same population mean either way given the defining conditional moments, positive regime probabilities and integrability. To interpret this causally we need the sequential identification assumptions in the chapter.

Pick a dose in advance. Suppose assignment has no atoms. Then we never observe this dose with positive probability. How can we tell whether the response there is zero or one? In singleDoseWitness we use two deterministic curves. One is zero everywhere. The other is one at just this dose and zero elsewhere. We get exactly the same observed distribution of dose and outcome but different means if we assign everybody this dose. Suppose instead we have continuity as in the quadratic example. If every open interval in the domain has positive probability and we know the curve almost everywhere, we know it everywhere. See continuousDoseUnique for the real line.

In the quadratic example I used the right density and set the outcome regression to zero. Why do I still have bias at bandwidth 0.5? In equation 3 fix the covariates and leave the estimator unnormalized. Take the kernel average of the error in the outcome regression and subtract the error at the dose we want. We still have this difference with the right density. In kernelDrift we get one more term if we misspecify the density. It involves both the error in the regression and the relative error in the density. Get the outcome regression right and we lose both terms without having to shrink the bandwidth.

How much bias remains after normalizing at a boundary? For the uniform-dose example, `boundaryAffineBias` takes a residual mean $a+sx$ over a uniform kernel centered at dose $d$, where $0\le d\le h$ and $d+h\le1$. The surviving window is $[0,d+h]$. Its mean residual exceeds the residual at $d$ by the signed amount $s(h-d)/2$. At zero the bias is proportional to bandwidth, and at $d=h$ it vanishes. Normalizing the weights reproduces constants throughout this region.

### A paired dose interval with unknown variance

Chapter 10 uses the known error variance in the simulation. We can also estimate it. For dose 6 minus dose 2, the estimate is 3.507 and the estimated standard error is 0.515. With 1,992 residual degrees of freedom, the 95% interval is $[2.498,4.517]$. The true contrast is 3.20.

We hold the doses and covariates fixed. Write $P$ for projection onto the seven columns of the outcome design. At each dose, we normalize the kernel weights to sum to one. Let $k$ be the difference between these weight vectors and $a$ the difference between the regression prediction weights. Theorems [`drEstimate`](oracle-clt/ProfileInference/KernelDesign.lean) and [`kernelPair`](oracle-clt/ProfileInference/KernelFit.lean) give

$$
u=(I-P)k,\qquad w=a+u,\qquad \widehat\Delta=w^\top Y.
$$

The correction $u^\top Y$ uses the same regression residuals that enter the ordinary variance estimate. In this sample the correction accounts for 76.7% of the conditional variance of the contrast. We add $k$ to the design when estimating the error variance and keep the original point estimate. Write $P_+$ for this enlarged projection. For $u\ne 0$, [`residualSplit`](oracle-clt/ProfileInference/KernelResidual.lean) gives

$$
\|(I-P)Y\|^2=\|(I-P_+)Y\|^2+
\frac{(u^\top Y)^2}{\|u\|^2}.
$$

The extra column removes exactly the squared component used by the correction. If $u=0$, the correction vanishes and we keep the original degrees of freedom.

Theorem [`dosePairCoverage`](oracle-clt/ProfileInference/KernelBook.lean) uses the chapter’s quadratic conditional mean, independent Gaussian errors of common positive variance, a full-rank outcome design and one linearly independent extra column. The two doses and both sets of weights must be fixed before drawing the outcome errors. The covariate offset cancels and

$$
\frac{\widehat\Delta-\Delta}
{\|w\|\,\|(I-P_+)Y\|/\sqrt{n-8}}\ \sim\ t_{n-8}.
$$

If we knew the error variance we could use the normal quantile. What do we do when we estimate it? We derive the [joint Gaussian law](oracle-clt/ProfileInference/KernelGaussian.lean) for the standardized contrast error and the independent residual coordinates. Divide a standard normal by the root mean square of the independent standard normals for the residuals. We take this as the definition of the [Student distribution](oracle-clt/ProfileInference/KernelStudent.lean). In Lean we get [coverage at a given critical value](oracle-clt/ProfileInference/KernelInterval.lean). In R we find the critical value. We haven’t justified choosing the contrast after looking at the outcomes or using the interval with a misspecified outcome model.

In the [R check](output/chapter10-kernel.md) I get the same estimates at all 21 points. I keep the design fixed and draw 12,000 new vectors of standard normal errors. How often do we cover 3.20? I get 95.07% with a Monte Carlo standard error of 0.20 percentage points. [R source](report/chapter10-kernel.Rmd).

### Two-period policy inference

We compare treating everyone twice with treating no one. Chapter 10 draws the first covariate uniformly on the unit interval and the first treatment by a fair coin. The second covariate equals a quarter of the first plus independent normal noise with standard deviation 0.5. The second treatment follows a logistic model with both the first treatment and the second covariate. The outcome equals the second treatment plus the second covariate and independent normal noise with standard deviation 0.3. The two backward regressions give policy means of 1.125 and 0.125. Theorem [`policyDifference`](oracle-clt/ProfileInference/LMTPBook.lean) verifies the contrast of one.

#### Where the oracle standard error comes from

Write $q_a=P(A_2=a\mid A_1=a,L_2)$ and $\varepsilon=Y-A_2-L_2$. The common baseline prediction cancels. Theorem [`policyInfluence`](oracle-clt/ProfileInference/LMTPBook.lean) gives the centered contrast score

$$
D=2(2A_1-1)(L_2-0.25L_1)+
2\left(\frac{A_1 A_2}{q_1}
-\frac{(1-A_1)(1-A_2)}{q_0}\right)\varepsilon.
$$

We integrate the four [treatment histories](oracle-clt/ProfileInference/LMTPPath.lean) at fixed covariates. The first term has variance one. The second has mean zero conditional on the history. Its variance depends on the [squared path weights](oracle-clt/ProfileInference/LMTPVariance.lean). Theorem [`oracleVariance`](oracle-clt/ProfileInference/LMTPError.lean) gives

$$
V=1+0.18\{E[1/q_1]+E[1/q_0]\}.
$$

The [moment-generating function](oracle-clt/ProfileInference/LMTPMoment.lean) of $L_2$ gives $V=1.79275$ after numerical evaluation. Thus the oracle standard error at 1,500 subjects is 0.03457. Theorem [`oracleWald`](oracle-clt/ProfileInference/LMTPFold.lean) proves asymptotic coverage for the mean of the paired oracle scores with their sample standard error. In 12,000 new samples the oracle interval covered one in 94.73% of draws, with a Monte Carlo standard error of 0.20 percentage points.

#### Which rows enter the fitted interval?

In `lmtp` 1.5.4, the two-fold TMLE estimates each policy mean by averaging first-period validation predictions. Each validation score also adds two residuals weighted by the first and cumulative density ratios. The fluctuations that target these residuals use training rows. Theorem [`meanGap`](oracle-clt/ProfileInference/LMTPScore.lean) separates the training correction from its change on validation rows.

We reproduced the fitted contrast of 0.992054 and the mean score difference of 0.986496. The largest absolute training equation mean was below $7\times10^{-11}$. The validation discrepancy was 0.16 standard errors. The reported standard error of 0.034657 equals the sample standard deviation of the paired score differences divided by $\sqrt{1500}$. The interval is $[0.9241,1.0600]$.

Theorem [`pairedExpansion`](oracle-clt/ProfileInference/LMTPInterval.lean) treats the estimate and the variance rows separately. For each policy we require the training correction to average $o_p(n^{-1/2})$. The change in first predictions between folds, the weighted regression imbalance and the weight errors times the true innovations must each have means of that order and vanishing empirical mean squares. At each period the [product of root mean square errors](oracle-clt/ProfileInference/LMTPRate.lean) for the cumulative weight and the training residual must be $o_p(n^{-1/2})$. The change in the residual correction between training and validation need only vanish in empirical mean square. Under [these conditions](oracle-clt/ProfileInference/LMTPTarget.lean), [`bookInterval`](oracle-clt/ProfileInference/LMTPBook.lean) gives standard error consistency, a standard normal limit for the studentized contrast and asymptotic coverage.

Theorem [`cappedAccuracy`](oracle-clt/ProfileInference/LMTPCap.lean) shows why we cannot apply this last result directly to the package defaults. The classifier odds use a denominator of at least 0.001. Each estimated ratio is at most 1,000 before further trimming. The true ratios are unbounded. On a set of positive probability, the squared contribution of the weight errors times the true innovations is at least one for every such fit. The proof uses a normal shock more than 1,000 standard deviations below its mean. It rules out one sufficient approximation to the oracle. The limiting law of the default fitted procedure remains open.

I checked all 3,000 denominators for each policy. None got as low as the floor. When I trimmed at the 99.9th percentile afterwards I changed three entries for each policy. How often do we cover one with our 95% intervals? I drew 600 more samples of 1,500 people the same way and did both fits again. We covered in 573 samples (95.5%, Monte Carlo standard error 0.85 percentage points). I got 0.03464 for the standard deviation of the estimates. If I average the standard errors I get 0.03493. This is for this design and sample size. [R verification](output/chapter10-lmtp.md), [replicates](output/chapter10-lmtp-fits.csv) and [R source](report/chapter10-lmtp.Rmd).

## Chapter 11. Bayesian causal inference

[Lean source](CausalEconometricsLean/BayesianEffects.lean). We have 1,000 draws and 2,000 people in the BART and BCF examples. Should I average over people or draws first? For the overall mean I can do either. See posteriorMean. But for the standard deviation I first average over people. Why? Everyone in a draw shares the same fitted surface. In posteriorVariance we see that we need the covariance for every pair. In bcfContrast we hold the prognostic inputs fixed and subtract the fitted control mean from the fitted treated mean as in equation 1. I tried keeping just the diagonal in the posterior covariance matrix. I got 0.00541 for the SD of the BART average and 0.00508 for BCF. Put back the off-diagonal terms and I get 0.04808 and 0.04366. We would have missed 98.7% and 98.6% of the variance of the respective averages. I kept the observed covariates fixed and used the matrices saved with the HTML book, each with 1,000 draws for 2,000 profiles. I got both intervals in the book. BART gives a mean of 1.97688, posterior SD 0.04808 and interval [1.87996, 2.07073]. BCF gives 1.98426, 0.04366 and [1.90294, 2.07180]. Both cover the realized simulation mean of 1.98527. For the draw-wise average effect, coda’s spectral effective sample size estimates are 650 for BART and 1,000 for BCF, giving Monte Carlo standard errors of 0.00189 and 0.00138 for the two posterior means. These single-chain diagnostics concern simulation error in the averages. We also refit each model three times on the same 2,000 observations, with seeds 42, 43 and 44, 200 burn-in draws and 1,000 retained draws per chain. Seed 42 reproduced both published posterior means. Across the three chains, the BART means ranged from 1.9764 to 1.9794 and the BCF means from 1.9798 to 1.9843. For the draw-wise average effect, rank-normalized split R-hat was 1.0008 for each model and bulk effective sample size was 1,898 for BART and 2,554 for BCF. The pooled central 95% intervals were [1.8823, 2.0713] and [1.8913, 2.0745], respectively. These diagnostics concern the average effect on this dataset.

Theorem `groupContrastVariation` gives the variance between two group means within a posterior effect draw. It equals the product of the group shares times their squared contrast. In Chapter 11 the split at $X_1=0.5$ captures 75.5% of the true effect variation across the observed profiles. The posterior mean of the draw-wise fraction is 51.9% under BART and 54.4% under BCF.

Theorem `posteriorTreatedProfileGap` checks how the target population changes a posterior effect summary. Within each draw, the average effect at the treated profiles minus the average at all observed profiles equals the empirical covariance of treatment and predicted effect divided by the treated share. Using the chapter’s 1,000 saved draws and 1,228 treated participants, the posterior mean of this gap was −0.00941 for BART and −0.00466 for BCF. The respective central 95% posterior intervals for the paired differences were [−0.02347, 0.00393] and [−0.01767, 0.00613]. The known gap for the realized profiles was −0.00030. In the generating population the gap is zero because treatment depends on the second covariate and the effect depends on the independent first covariate.

Theorem `posteriorDrawPairing` checks why the BART code subtracts the treated and control predictions from the same posterior draw. Reordering one arm preserves both arm means, but it changes the variance of their difference by twice the loss in their sample covariance. For example, if the two arms both predict 0 in one draw and 2 in another, the paired effects are both zero. Reversing the control draws produces effects of −2 and 2 from the same predictions.

Take the treatment and the second covariate we generated in Chapter 11. Multiply treatment by 2 and the covariate by 0.5 and add them. Don’t add an error. What slope should we get on treatment? We know it’s 2. But center both regressors and put a penalty equal to the sum of squares of the centered covariate on its slope. I get 2.02363 for treatment even though we didn’t penalize treatment at all. In prognosticShrinkage we use the correlation between the two regressors to show how the baseline slope we shrink shows up in the treatment coefficient. This is an example of regularization-induced confounding. For BCF itself we used trees with priors and allowed heterogeneous effects.

For the BART–BCF comparison of conditional effects, `posteriorSurfaceError` splits the squared error averaged over profiles and posterior draws into two quantities. The first measures error in the posterior mean at each profile. The second measures dispersion around that mean. For BART the saved draws give 0.10717 = 0.04878 + 0.05839 (rounded). For BCF they give 0.09879, with components 0.04723 and 0.05156. About 82% of the reduction in draw-averaged loss comes from lower dispersion. The posterior-mean predictions have similar root mean squared errors, 0.221 and 0.217 respectively. This comparison uses the known effects at the 2,000 observed profiles in one simulated dataset.

How variable is the conditional effect at a randomly chosen observed profile? Give equal weight to each profile and posterior draw. Applying `posteriorSurfaceError` with the matrix transposed and the overall mean as the reference decomposes this variance into the average within-draw variance across profiles plus the variance of the draw-wise averages. The resulting standard deviation is 0.60815 for BART and 0.63252 for BCF. The first component accounts for 99.38% and 99.52% of these variances. The standard deviations of the draw-wise averages are only 0.04805 and 0.04363 under the same empirical probability convention. This comparison concerns variation in conditional mean effects across the observed profiles.

With the pointwise 95% intervals we covered the true effect at 1,937 of our 2,000 profiles for BART and 1,920 for BCF. Now I took the intervals as given and counted the draws that stayed inside for all 2,000 people. I found just two draws for BART and three for BCF. Try this instead. Take one draw. For each person subtract the posterior mean and divide by the posterior standard deviation for that person. Take the largest of the 2,000 absolute values. Repeat and sort the 1,000 maxima. For BART number 950 was 4.41345 and for BCF it was 4.77564. With these critical values I got 950 entire draws in each band. I also covered the truth everywhere in this sample. We check the construction in simultaneousProfileBand. I used the saved draws from just this one dataset.

In individualGainCouplings we ask how to interpret a pointwise interval. Fix the covariates. In the simulation each person has the same standard normal error with and without treatment. So everybody with these covariates gains the conditional average effect. Just switch the sign of the error under treatment. The gains are now normal with the same mean and standard deviation 2. Yet we kept exactly the same outcome distributions in both arms. Even if we knew these distributions we couldn’t tell how much the gains vary.

Theorem `profileVarianceSplit` verifies the denominator used in the BART and BCF group comparison. Within any posterior draw, total variance across the observed profiles equals the weighted within-group variance plus $p(1-p)(\bar\tau_H-\bar\tau_L)^2$. With nonnegative profile weights and positive total variance, the explained fraction therefore lies between zero and one. Its complement measures variation among profiles in the same group within that draw.

Theorem `posteriorGroupVariation` separates variation between the two groups from uncertainty about their contrast. Let $g$ be the difference between group means in a posterior draw and $p$ the observed high-group share. Averaging $p(1-p)g^2$ over draws gives the variation between the posterior mean group effects plus $p(1-p)$ times the posterior variance of $g$. In the saved BART draws the components are 0.18873 and 0.00178, summing to 0.19051 squared outcome units. In BCF they are 0.21439 and 0.00169, summing to 0.21608.

### How BART updates a tree

In Chapter 11’s `bart-fit` example, each posterior draw contains 200 trees. Theorem [`packageInvariant`](oracle-clt/ProfileInference/BARTForest.lean) verifies a single tree update conditional on the other trees and the noise scale. If that tree starts with its conditional posterior distribution, a grow or prune proposal followed by new leaf draws leaves the distribution unchanged.

#### Leaf draws and split probabilities

We remove tree $j$ from the current fit. The partial residuals $r_i$ use the new values of trees before $j$ and the previous values of trees after $j$. Theorem [`replaySweep`](oracle-clt/ProfileInference/BARTBackfit.lean) verifies the order. In one leaf let $w_i$ be the inverse noise variance, $b=\sum_i w_i$ and $M=\sum_i w_i r_i$. With independent normal errors and a $N(0,v)$ prior on the leaf parameter, [completing the square](oracle-clt/ProfileInference/BARTLeaf.lean) gives

$$
\theta\mid r,\text{partition}\ \sim\
N\left(\frac{M}{v^{-1}+b},\,\frac{1}{v^{-1}+b}\right).
$$

Theorem [`gaussianUpdate`](oracle-clt/ProfileInference/BARTGaussian.lean) verifies the random draw. Integrating over the leaf parameter gives the log likelihood relative to a zero leaf contribution,

$$
\ell(b,M)=-\frac12\log(1+bv)+\frac{M^2v}{2(1+bv)}.
$$

The [partition proof](oracle-clt/ProfileInference/BARTTree.lean) groups observations by their terminal nodes. Theorem [`jointPosterior`](oracle-clt/ProfileInference/BARTEvidence.lean) shows that the posterior of all leaf values at fixed structure is the product of their Gaussian laws.

For a proposed split the log evidence changes by $\ell_L+\ell_R-\ell_P$, for the two children and their parent. The [grow and prune ratios](oracle-clt/ProfileInference/BARTProposal.lean) account for the tree prior and the proposal probabilities in both directions. The split rule cancels when its probability is the same in the prior and the proposal. We verify the [proposal probabilities](oracle-clt/ProfileInference/BARTStructure.lean), including the mass of rejected choices, and [detailed balance](oracle-clt/ProfileInference/BARTMetropolis.lean). The [joint update](oracle-clt/ProfileInference/BARTJoint.lean) redraws the leaves even when the tree structure stays fixed.

At a leaf we have to have at least five observations. We put positive prior mass on each of finitely many trees we allow. Given the routing and proposal maps above we need the prior to factor as specified and we need the reverse moves to calculate the local ratios. In the [full sweep proof](#the-full-bart-sweep) we average over the other trees and the noise variance.

#### Replaying the saved forest

Theorem [`forestEffect`](oracle-clt/ProfileInference/BARTForest.lean) writes the draw-wise average effect as a sum of leaf values. Each coefficient is the fraction of observed profiles reaching that leaf with treatment set to one minus the fraction reaching it with treatment set to zero. A tree without a treatment split contributes zero. Theorem [`contrastGaussian`](oracle-clt/ProfileInference/BARTContrast.lean) gives the conditional distribution of one tree’s contribution at its update. Its variance is the sum of squared coefficients times leaf posterior variances.

We reconstructed all 1,000 saved forests. The largest absolute error in a draw-wise average effect was below $3\times10^{-15}$. An average of 48.534 trees per draw split on treatment. The 999 transitions between saved forests contain 199,800 tree updates. We counted 28,457 grows and 28,464 prunes. The remaining 142,879 kept the same structure. Numerical integration agreed with the log evidence changes to within $2\times10^{-13}$ for the first accepted structure change per sweep.

In standardizing the draws I first had to decide which estimate of the noise scale to use. Take the scale at the end of the sweep we are checking and we would be one step ahead. [BART 2.9.10](https://raw.githubusercontent.com/cran/BART/2.9.10/src/cwbart.cpp) updates it after the forest. So I used the previous one. Starting from the first saved forest I got 445,228 standardized leaf draws with mean 0.00094 and standard deviation 0.99947. I could also standardize 48,482 tree contributions with positive conditional variance. I got −0.00520 and 1.00261. We haven’t kept the proposals we turned down so we can’t check those from the saved states. [R verification](output/chapter11-bart.md), [R source](report/chapter11-bart.Rmd) and [replay code](code/bart_replay.cpp).

### The full BART sweep

Theorem [`forestInvariant`](oracle-clt/ProfileInference/BARTSweep.lean) verifies the joint update. Suppose the forest and the noise variance start with their joint posterior distribution. Update the trees in order and then draw the noise variance once. The result has the same joint distribution. The proof works for any finite number of trees. Theorem `eventInvariant` states the result for every measurable event.

Let $F_i$ be the sum of the tree predictions at profile $i$, $y_i$ the centered outcome and $R(F)=\sum_i(y_i-F_i)^2$. We use precision $t=1/\sigma^2$. Conditional on the prior calibration in [`wbart.R`](https://raw.githubusercontent.com/cran/BART/2.9.10/R/wbart.R), take independent tree priors and an independent $\operatorname{Gamma}(\nu/2,\nu\lambda/2)$ prior for $t$. The second argument is the rate. With independent Gaussian errors of common variance the likelihood is proportional to

$$
t^{n/2}\exp\{-tR(F)/2\}.
$$

Theorem `precisionPower` counts a factor $\sqrt t$ for each observation. The power of $t$ cancels when we update a tree. It changes the shape of the posterior when we draw the noise variance. The [Gamma calculation](oracle-clt/ProfileInference/BARTGamma.lean) gives

$$
t\mid F,y \sim \operatorname{Gamma}\left(\frac{\nu+n}{2},
  \frac{\nu\lambda+R(F)}{2}\right).
$$

Equivalently, draw $Q\sim\chi^2_{\nu+n}$ and set $\sigma=\sqrt{(\nu\lambda+R(F))/Q}$. Theorem [`scaleInvariant`](oracle-clt/ProfileInference/BARTScale.lean) verifies this step at fixed forest. Here $\nu=3$ and $n=2{,}000$.

To combine the steps we [integrate over one tree](oracle-clt/ProfileInference/BARTProduct.lean) in the prior, including its structure and all its leaf parameters. [Removing its contribution](oracle-clt/ProfileInference/BARTState.lean) leaves the partial residuals used in the single-tree proof. We [verify measurability](oracle-clt/ProfileInference/BARTTransition.lean) and apply the conditional identity at each position. Theorem `sweepInvariant` permits any fixed list of tree indices followed by one noise draw. It assumes the finite proposal model above, normalized tree probabilities and the specified random draws. Invariance alone gives no bound on the error after 200 burn-in iterations.

#### Checking the scale draws

We reran [BART 2.9.10](https://raw.githubusercontent.com/cran/BART/2.9.10/src/cwbart.cpp) with seed 42 and recorded $Q$ and $R(F)$ at every iteration. All 1,200 noise scales and all 2,000,000 retained fitted values matched the chapter cache exactly. Recomputing $R(F)$ from the saved predictions recovered each retained scale within $1.6\times10^{-15}$. Using the preceding forest gave a median absolute error of 0.00286. This checks the timing and arithmetic in one run. The compiled sampler and its random number generator remain outside the proof. [R verification](output/chapter11-sweep.md), [R source](report/chapter11-sweep.Rmd) and [build script](code/bart_noise.R).

### When does shrinkage change the BCF effect?

Say we add the estimated propensity score to the prognostic forest as in Chapter 11. This can help us predict the untreated outcome. I would be careful about going further. Even if we split on exactly the right score we can change the treatment effect estimate by shrinking the prognostic fit. [Hahn, Murray and Carvalho](https://arxiv.org/pdf/1706.09523#page=7) discuss how to reduce bias in finite samples.

#### A counterexample with the true score

Take two strata of six people each. The treatment probabilities are $1/3$ and $2/3$. Exactly two and four people receive treatment. The untreated means are $-1$ and $1$, and the treatment effect is zero. Use one prognostic tree split at a score of $1/2$ and a common treatment coefficient. Give the three coefficients independent standard normal priors and use independent standard normal errors.

With the uncentered treatment indicator, [`separateShift`](oracle-clt/ProfileInference/BCFCounter.lean) gives an expected posterior mean of $2/29$ for the effect. We average over outcome noise holding treatment and covariates fixed. Shrinking the two fitted baselines toward zero leaves a larger positive residual in the stratum with more treated people. With treatment coded as $2D-1$, the treated minus untreated contrast is twice the coefficient and its expected posterior mean is $8/83$. Coding treatment as $D-\pi$ removes the shift here because the treatment residual sums to zero within both leaves.

#### The exact condition at fixed trees and scales

Write $A=[U,V]$ for the two blocks of leaf indicators after scaling. Each column includes its prior standard deviation, its forest loading and the inverse noise standard deviation. The moderator block also includes the treatment coding. Let $y$ be the centered outcome in noise units and $c$ the coefficients of the contrast. For independent standard normal leaf coordinates, [`gaussianMean`](oracle-clt/ProfileInference/BCFMean.lean) gives

$$
E[c^\top\theta\mid y,A]=w^\top y,\qquad
w=A(I+A^\top A)^{-1}c.
$$

We prove [positive definiteness](oracle-clt/ProfileInference/BCFGram.lean) even with repeated columns, check [integrability](oracle-clt/ProfileInference/BCFDensity.lean) and reflect the density about the solution of the normal equations. The change from adding a baseline signal $h$ is exactly $w^\top h$. For this contrast it vanishes for every signal in the prognostic span precisely when $U^\top w=0$.

Theorem [`allContrasts`](oracle-clt/ProfileInference/BCFBias.lean) gives the stronger condition for every moderator coefficient and every prognostic signal. It is $V^\top U=0$. If the moderator indicators are multiplied by $D-\hat\pi$, [`centeredProtection`](oracle-clt/ProfileInference/BCFBias.lean) requires the observed and fitted treatment counts to agree in every [intersection of the two sets of leaves](oracle-clt/ProfileInference/BCFDesign.lean), assuming nonzero column scales. Adding a score predictor imposes no such equations.

#### What the chapter fits

The [bcf 2.0.2 wrapper](https://raw.githubusercontent.com/cran/bcf/2.0.2/R/bcf.R) reports a baseline and contrast from two latent forests $G,H$. With outcome standard deviation $s$ and sampled loadings $a,b_0,b_1$,

$$
\mu=\bar Y+s(aG+b_0H),\qquad \tau=s(b_1-b_0)H.
$$

At fixed loadings, independent latent forests with finite second moments give $\operatorname{Cov}(\mu,\tau)=s^2b_0(b_1-b_0)\operatorname{Var}(H)$ at a profile. The two reported functions share $H$. Theorem [`priorCov`](oracle-clt/ProfileInference/BCFEffect.lean) verifies the covariance. Theorems `forestATE` and `packageShift` verify the contrast and response in outcome units.

We reran the chapter chain, saved 250,000 trees and recovered the two million cached effects within $2.3\times10^{-13}$. Every retained prognostic forest split on the fitted score. At each state we held the partitions and scales fixed and calculated the Gaussian conditional mean with and without the centered signal $0.5(X_2-\bar X_2)$. The signal raised the estimate in all 1,000 states, by 0.00308 on average. The data selected the trees and scales. This calculation does not estimate the bias of refitting BCF on new samples.

### Checking the BCF scale update

Consider the prognostic hierarchy $\delta\sim\operatorname{Gamma}(1/2,1/2)$ with independent leaves $u_j\mid\delta\sim N(0,v/\delta)$. Here $v=4/200$ in standardized outcome units. With $k$ leaves and $S=\sum_j u_j^2/v$, [`fullConditional`](oracle-clt/ProfileInference/BCFPrior.lean) gives the shape and rate

$$
\delta\mid u\sim\operatorname{Gamma}\left(\frac{1+k}{2},\frac{1+S}{2}\right).
$$

The [C++ update](https://raw.githubusercontent.com/cran/bcf/2.0.2/src/bcf_clean_overpar.cpp) divides the squared leaf values by the current variance $v/\delta_{\rm old}$. This gives the rate $(1+\delta_{\rm old}S)/2$. We verified the sum of squares against the recorded inputs in all 1,000 retained iterations.

Theorem [`scaleFailure`](oracle-clt/ProfileInference/BCFStationary.lean) proves that this step at fixed leaves fails to preserve the conditional distribution above whenever $k\ge2$ and $S>0$. Starting in that distribution, the [mean reciprocal](oracle-clt/ProfileInference/BCFScale.lean) changes unless $S=k$. In that case the mean itself increases. Theorem `correctedDraw` verifies the draw using $v$ in the denominator.

I ran the program twice with the same seed. The only change I made in the temporary build was in the denominator. I tried three seeds in all. Each time I got a difference of less than 0.005 in the estimated average effect. But if I compare the two conditional effects for each person and take the root mean square of the differences I get from 0.047 to 0.093. And look at the precision multiplier in the three new chains. How many draws did we effectively have? I estimate only 3 to 21. The means range from 0.47 to 6.35. We can’t tell from these short chains that we have convergence or how much difference we would get in stationarity. We checked one transition mathematically under the stated hierarchy.

[R verification](output/chapter11-bcf.md), [R source](report/chapter11-bcf.Rmd), [temporary builds](code/bcf_trace.R), [tree parser](code/bcf_trees.cpp) and [paired chains](code/bcf_chains.R).

## Chapter 12. Difference-in-differences

[Lean source](CausalEconometricsLean/DifferenceInDifferences.lean). For equations 2–8 take our two-period DiD and subtract the post-treatment ATT in the population. In didGap we are left with the difference in untreated trends less any anticipation at baseline. With parallel trends and no anticipation this gives us didIdentifies. What if we use an already treated cohort for comparison? In alreadyTreatedContrast we get the late cohort’s effect less the change in the early cohort’s effect. For counts we can use equal proportional growth in the absence of treatment and a positive initial control mean to calculate the counterfactual post mean. See multiplicativeCounterfactual.

For the dynamic event-time model, `dynamicEventResponse` unrolls the recurrence for total effects. With persistence 0.5 and increments 1, 0.6 and 0.2, the total response rises to 1.1 before falling to 0.75. We [derive the recurrence from paired outcomes](#which-persistence-parameter-does-the-path-identify) and [check the feedback extension](#how-much-persists-through-feedback).

Theorem `repeatedCrossSectionGap` holds the baseline composition fixed as a reference. For two subgroups, the change in the treated post-period mean from reweighting equals the change in the first subgroup’s share times the post-period difference between subgroup means. Subtract the analogous control term to obtain the change in DiD. As a deliberate selection check, we kept all 20 counties adopting in 2004 for the 2003 mean, then kept only the ten above the cohort median of 2003 log employment for the 2004 mean. With the same never-treated controls, the raw contrast moved from −0.01050 to 1.20771 log points. The entire increase of 1.21821 equals the composition term. The original panel includes all 20 counties in both years.

Say we have two cohorts of the same size and three periods. One cohort adopts in period two and the other in period three. For the two treated observations in the first cohort let the effects be 1 and 5. For the second cohort let the effect be 1. What do we get from the regression with cohort and time effects? I get −1. To see why, regress treatment on the two sets of fixed effects. The residuals sum to zero for each cohort and for each period. In twfeEffects we assume we can add cohort and time effects to get the untreated cell means. Solving the score equation, we weight each treated effect by the residual divided by the sum of the residuals over the treated cells. In our example we get 1, −0.5 and 0.5. I get the same three weights and the same coefficient in R using the six cells. For two adoption cohorts, twoCohortBacon decomposes the residualized regression score into the early-versus-late and late-versus-early contrasts. Count the periods before anybody adopts and those after everybody adopts. Divide each count by their sum. Both weights are positive and add to one. In our example we have one period each. Take half of 1 and half of −3 and we get −1 again. We tried this in R for 27 balanced panels varying the adoption dates and using cohorts of unequal size. Theorem pooledPairSlope verifies the cohort-pair aggregation for any finite number of cohorts and periods. Applied to time-demeaned treatment and outcome series, the ratio of pooled pair cross-products equals the ratio of the summed within-date covariances. A four-cohort R check with unequal cohort sizes and a never-treated cohort recovered the fixed-effects coefficient of 1.121475 from all six pairs. To calculate the weight in adoptionDateMass I first multiply the sizes of the two cohorts. I multiply again by the number of periods between adoptions. For one comparison I then multiply by the number of periods before either adopts and for the other by the number after both adopt. I can leave out the common panel length since it cancels when I divide by the sum of the weights. If one cohort never adopts we put zero weight on the second comparison. Theorem normalizedComparisonWeights verifies normalization and the weighted-average identity. An independent five-cohort R example, including always-treated and never-treated cohorts, reproduced the regression coefficient of 8.128503 from the date-based weights. Theorem datedComparisons now derives the two weighted comparisons from the period-by-period outcome gaps for any cohort pair. It uses the observed dates before, between and after adoption, including empty blocks. Theorem normalEquationPairSlope connects the regression normal equation on cohort-demeaned observations to the pooled pair slope. With nonzero residual treatment variation that slope is the unique solution. Theorem datedPanelSlope now performs that substitution for the full balanced-panel slope equation. It orders the two adoption dates within each pair, reverses the outcome gap when necessary and aggregates the dated comparisons across all pairs. Pairs with equal adoption dates contribute zero. With nonzero residual treatment variation, the resulting ratio is the unique regression slope.

For the county employment example, `comparisonPoolGap` isolates the choice of controls in a single unadjusted comparison. From 2003 to 2004 the 309 never-treated counties had a mean log-employment change of −0.06263, while the 171 counties adopting after 2004 averaged −0.03773. For the 20 counties adopting in 2004, the raw DiD was −0.01050 with never-treated controls and −0.01937 with both control groups. The difference is exactly the later adopters’ share of the pooled controls, 171/480, times the difference between the two control trends. This calculation holds the treated cohort, dates and outcome fixed. The chapter’s aggregate adjusted estimates also involve other cells and covariate adjustment.

Theorem `eventTimeComposition` decomposes the change in the reported effect between two exposure horizons. It equals the change for the continuing cohorts using their original relative weights, plus the exiting share times the difference in adoption-year effects between continuing and exiting cohorts. In the county example the continuing cohorts’ change was -0.05195 log points. The change in composition contributed +0.02782, giving −0.02413 overall. This decomposition uses the fitted cohort-year effects in book commit `a14946a`.

What would the change from adoption to one year later look like with the original cohort weights? The 2007 cohort contains 131 of 191 treated counties and has no second observation after adoption. Using the chapter’s fitted Callaway–Sant’Anna effects, the 2004 and 2006 cohorts contribute −0.01533 log points under the original weights. If the missing change for the 2007 cohort lies between −0.05 and 0.05 log points, the full-cohort change can range from −0.04962 to 0.01896. Theorem `missingHorizonRange` proves each value is attainable under the supplied bounds. This sensitivity range holds the fitted effects fixed and excludes sampling uncertainty.

For California Proposition 99, `syntheticWeightInteraction` separates the change from ordinary DiD to synthetic DiD into donor reweighting, pre-period reweighting, and their interaction. Starting at −27.35 packs per capita, changing only donor weights adds 11.23 and changing only time weights adds 7.58. Changing both also contributes −7.06 from their interaction, giving the fitted −15.60. The interaction arises because changing donors changes which California–donor gaps the time weights average.

Suppose the untreated outcomes have a unit effect, a time effect and one common factor with a different loading for each unit. What is left of these in synthetic DiD? We lose both additive effects. Take the difference in loadings between the treated unit and its synthetic control. Multiply by the change in the factor from before to after treatment. Use our fitted weights in both calculations. This is the term left in syntheticFactorGap. We only need balance in one of the two comparisons to get zero. I applied the fitted state and year weights to the California Proposition 99 sales matrix and got −15.60383 packs per capita as in the package. We can check the arithmetic this way. We don’t know either of the two latent differences for California.

What happens if we ignore our neighbors? Take two periods with a common untreated trend, a constant direct effect and additive spillovers. In pooledExposureGap we multiply the spillover effect by the difference in the fractions exposed in the two arms to get the bias. In didint we use a separate score for each exposure. Given the baseline covariates, multiply the error in predicting the outcome change by the relative error in the joint probability of cohort and exposure. In exposureScoreBias we get a term like this from each arm. Where we have overlap we can get either prediction right in an arm and lose the bias from that arm. We still need the chapter’s parallel trends and exposure assumptions to interpret the population comparison causally.

For staggered adoption, `sharedCellVarianceGap` shows how reusing controls across cells affects the reported standard error. The variance difference depends on products of the contributions from the same unit in different cells. When those contributions have the same sign, treating cells as independent understates the standard error. When they have opposite signs, it can overstate it. With two equally weighted cells and unit contributions of 1 and −1 in each, the joint standard error is about 0.707 and the independence calculation gives 0.5. Reversing the signs in the second cell gives a joint standard error of zero and the same independence estimate.

### Which comparisons does linear ETWFE fit?

In Equation 11, what replaces the untreated change for a cohort that adopts in period $c$? We number dates from zero. Let $p_c$ average the units in that cohort. We use a balanced panel with $c>0$. The regression has unit or cohort intercepts, date effects and free cohort-by-date effects after adoption. We allow the cohort, date and cohort-by-date terms to interact with one time-invariant covariate $x$. Setting $x=0$ gives Equation 11.

For the default fit, let $\bar Y_{i,<j}$ denote the average over dates before $j$. Among units still untreated at $j$, regress $Y_{ij}-\bar Y_{i,<j}$ on $1,x_i$. Write $b_j(c)$ for the prediction at the mean of $x$ in cohort $c$. At each date used below, we need untreated observations and either variation in $x$ among them or a common covariate mean with the target cohort. A prediction can extrapolate outside the range of the controls.

Theorem [`notYetFit`](oracle-clt/ProfileInference/DIDBook.lean) gives the fitted mean interaction at $t\ge c$.

$$
\widehat{\lambda}_{ct}
= p_c(Y_t-\bar Y_{<c})
- b_t(c) - \sum_{j=c}^{t-1}\frac{b_j(c)}{j+1}.
$$

We compare the cohort with its entire untreated history. The last two terms recover the common change over that same interval. To see the weights, adding date $j$ to a running mean moves it by $1/(j+1)$ times the difference from its previous value.

We start at the [least-squares objective](oracle-clt/ProfileInference/DIDObjective.lean). The [normal equations](oracle-clt/ProfileInference/DIDPanel.lean) for [free cells](oracle-clt/ProfileInference/DIDScore.lean) remove their residual moments from the date and cohort equations. For the units still untreated at $j$, [`survivorHistory`](oracle-clt/ProfileInference/DIDContrast.lean) gives zero residual moments over all earlier dates combined. The [prediction weights](oracle-clt/ProfileInference/DIDWeights.lean) reproduce affine functions. The [running mean identity](oracle-clt/ProfileInference/DIDTime.lean) and the [cohort equation](oracle-clt/ProfileInference/DIDEvent.lean) then give the formula.

With `cgroup = "never"`, the regression frees the leads and omits only date $c-1$ for each adopting cohort. Theorem [`neverFit`](oracle-clt/ProfileInference/DIDBook.lean) gives the treated change from that date less the fitted change for the never-treated at the cohort mean of $x$. It applies to leads as well as lags. In the default model [`noPretest`](oracle-clt/ProfileInference/DIDComparison.lean) gives zero for every lead by construction.

Suppose the untreated mean is $a_i+u_t+v_tx_i$ and there is no anticipation. Allow any unit-specific treatment effect after adoption. Theorems [`pooledError` and `anchoredError`](oracle-clt/ProfileInference/DIDLinear.lean) give the estimation error exactly. Apply the same comparison to outcomes minus their means. Hence on the mean panel both fits recover the cohort's mean effect. These assumptions concern the unobserved untreated outcomes. Once all units have adopted, [`lastAdoption`](oracle-clt/ProfileInference/DIDRestriction.lean) shows that every cell effect at that date can shift by the same arbitrary amount while the date effect offsets the shift. All predictions stay fixed.

### What changed in the county estimates?

Theorem [`fittedGap`](oracle-clt/ProfileInference/DIDComparison.lean) separates two changes. First we keep the never-treated counties as controls and average over all pre-treatment dates. Then we change the control pool at each date. We weight the seven post-treatment cells by their county counts.

| Step | Change in log employment | ATT |
|:---|---:|---:|
| Never-treated controls and final pre-treatment date | | −0.04196861 |
| Average over all pre-treatment dates | −0.00919367 | −0.05116228 |
| Include later adopters while untreated | +0.00053525 | −0.05062703 |

In this order, nearly the entire difference comes from the baseline. For the 2007 cohort, all 131 counties have just one treated year. Changing the baseline moves their fitted effect by $-0.017165$. Changing controls adds zero because only never-treated counties remain available in 2007.

Why do two estimates round to $-0.042$? Theorem [`doublyRobustGap`](oracle-clt/ProfileInference/DIDAdjustment.lean) shows that the never-treated regression estimate minus the panel doubly robust estimate equals the normalized odds-weighted mean control residual. It vanishes when the control weights are affine in $x$. With the fitted logit the aggregate correction is $-0.00021684$. Subtracting it gives the Callaway–Sant’Anna estimate of $-0.04175177$.

Switching to unit effects adds the unit mean residual to each intercept by [`unitFit`](oracle-clt/ProfileInference/DIDInfluence.lean). For a unit cluster, apply the fitted comparison to the residuals in that cluster with all other rows set to zero. The [cluster normal equations](oracle-clt/ProfileInference/DIDCluster.lean) give its contribution. Theorem `sameCovariance` proves that the sum of cross-products of these contributions is unchanged, including for fixed weighted averages of cells. Finite-sample multipliers can differ. Without covariates, Sun–Abraham and never-treated ETWFE give the same ATT of $-0.03995128$ and uncorrected clustered standard error of $0.01174669$. Counting 17 versus 20 parameters gives reported standard errors of $0.01179628$ and $0.01180341$.

### Checking the linear examples

We used both book panels, both control specifications and fits with and without the covariate. Across the eight regressions the largest absolute difference between our cell calculations and `etwfe` was below $3.4\times10^{-13}$. We also checked the overall, event and calendar averages, their covariance matrices and the reported standard errors.

In the second example we use the supplied 500-unit panel with three adoption cohorts and 262 never-treated units. We average the recorded effects for the 559 treated unit-years. The target is $3.677438$ and the adjusted estimate is $3.672084$ with standard error $0.172081$. They differ at three decimal places. All seven nominal intervals contain their targets in this panel. This check does not establish repeated-sample coverage.

[Calculations](output/chapter12-etwfe.md) · [R source](report/chapter12-etwfe.Rmd) · [Regression and weight calculations](code/did_linear.R). We used `did.qmd` at book commit `9068c14`. The proofs concern balanced linear regressions.

### What does Poisson ETWFE estimate?

We use the chapter's never-treated comparison and no additional regressors. For an adopting cohort $g$, let $b=g-1$ be its last untreated date. Let $m_{gt}$ be its sample mean at date $t$. Row $0$ denotes the never-treated group. Theorem [`poissonCell`](oracle-clt/ProfileInference/CountMargins.lean) gives

$$
q_{gt}=m_{gb}\frac{m_{0t}}{m_{0b}},\qquad
\widehat{\tau}_{gt}=m_{gt}-q_{gt},\qquad
\exp(\widehat{\lambda}_{gt})=\frac{m_{gt}}{q_{gt}}.
$$

We multiply the cohort's baseline mean by the growth factor among controls. Subtraction gives the estimated change in counts. Division gives the fitted rate ratio. For logit, [`binaryCell`](oracle-clt/ProfileInference/CountMargins.lean) applies the same growth calculation to odds. We convert the resulting odds $q$ to a probability $q/(1+q)$ before subtracting from the observed proportion.

Why do four means suffice? Cohort and date effects with all leads and lags except the reference dates can reproduce any table of indices. We minimize the [negative log likelihood](oracle-clt/ProfileInference/CountFamily.lean) over this table. Theorem [`fitsMeans`](oracle-clt/ProfileInference/CountSaturated.lean) shows that the fitted response in each populated cell must equal its sample mean. A finite fit exists exactly when every cell mean is positive for Poisson or strictly between zero and one for logit. On population means, [`identifies`](oracle-clt/ProfileInference/CountMargins.lean) recovers the effect when the baseline and control observations are untreated and untreated changes agree on the link scale.

### Can we average over unit intercepts?

For this balanced Poisson specification we can. Within a cohort write $R_i$ for a unit total, $S_t$ for a date total and $M$ for the cohort total. Theorems [`profile`](oracle-clt/ProfileInference/CountUnit.lean) and [`unitExists`](oracle-clt/ProfileInference/CountProfile.lean) give

$$
\widehat{\mu}_{it}=\frac{R_i S_t}{M}.
$$

A finite fit exists exactly when all unit and cohort-date totals are positive. The fitted counts reproduce both sets of totals. Switching off a cell interaction multiplies every fitted count in that cell by the same factor. Theorem [`sameEffects`](oracle-clt/ProfileInference/CountAggregate.lean) proves that the unit and cohort fits give identical interactions and average response differences. This narrows the chapter's claim about incidental parameters. It says nothing about the accuracy of individual intercept estimates.

The exponential link matters. Take two units with baseline odds $2$ and $1/2$. The mean probability is $1/2$. Doubling both odds gives a mean probability of $13/20$. Doubling the odds associated with the original mean would give $2/3$. Theorem [`noLogitShift`](oracle-clt/ProfileInference/CountIndex.lean) rules out a single logistic intercept that works at both dates.

### The count simulation

We regenerated 400 units over six dates. Three cohorts of 100 adopt at dates 3, 4 and 5. The remaining 100 never adopt. Given independent $\alpha_i\sim N(0,0.3^2)$, the counts are independent Poisson draws with log mean $1+0.2t+\alpha_i+0.4D_{it}$. All 2,400 observations match the chapter cache.

The common treatment multiplier is $e^{0.4}=1.491825$. Over the 900 treated observations the realized mean untreated count is $7.649337$. Multiplying by $e^{0.4}-1$ gives a conditional ATT of $3.762133$. Integrating over the Gaussian intercepts gives $E[e^{\alpha_i}]=e^{0.045}$ and an ATT of $3.789560$. Theorems [`gaussianMean`, `levelTrends` and `logTrends`](oracle-clt/ProfileInference/CountIndex.lean) distinguish these calculations. The realized cohort means of $e^{\alpha_i}$ range from 1.0113 to 1.0574. Their untreated log changes coincide. Their level changes coincide after averaging over the intercept distribution.

| Effect in counts | Conditional target | Estimate | Clustered SE |
|:---|---:|---:|---:|
| Overall | 3.7621 | 3.9901 | 0.3297 |
| Adoption | 3.1263 | 3.0957 | 0.2925 |
| One year later | 3.8185 | 4.2869 | 0.3339 |
| Two years later | 4.1656 | 4.2430 | 0.5152 |
| Three years later | 4.6933 | 5.2775 | 0.8147 |

The true count effects grow. The estimates dip between years one and two. The nine fitted post-treatment rate ratios range from 1.4300 to 1.6700. Event time $-1$ is fixed at zero. The joint Wald statistic for the other three leads is $2.861$ with a chi-squared reference $p=0.414$. These leads cannot establish parallel trends after adoption.

Theorem [`aggregateDerivative`](oracle-clt/ProfileInference/CountCluster.lean) differentiates a fixed weighted average of the comparisons. We perturb one unit's weight in all dates and keep the aggregation weights fixed. The largest difference between the analytic and numerical derivatives was below $2.8\times10^{-11}$. We reproduced the package's clustered standard errors within $1.8\times10^{-7}$, including a separate logit check using the indicator of at least six counts. With unit intercepts, the largest difference from the Poisson cohort fit in average cell effects was below $3.1\times10^{-14}$.

### Taking logs of counts

Let $H(x)=E[\log(1+Y)]$ for $Y\sim\operatorname{Poisson}(x)$. We [differentiate the Poisson series](oracle-clt/ProfileInference/CountLogShift.lean). Theorem [`rateBounds`](oracle-clt/ProfileInference/CountRate.lean) gives $0<xH'(x)\le 1-e^{-x}$. Thus for $0<a<b$, [`poissonLogGain`](oracle-clt/ProfileInference/CountEffect.lean) gives

$$
0<H(b)-H(a)<\log(b/a),\qquad H(b)-H(a)\le b-a.
$$

A positive log-rate effect always exceeds the gain in expected log counts with one added. At a fixed rate ratio the latter gain tends to zero as the baseline mean tends to zero.

In this panel the log-rate effect is 0.4. The conditional mean gain on the transformed outcome is 0.373821. The chapter also switches to the default comparison group for the linear fit. Its contrast applied to the untreated transformed means contributes $-0.001544$. The expected regression estimate conditional on the unit effects is 0.372277. We observed 0.380472.

[Calculations](output/chapter12-count.md) · [R source](report/chapter12-count.Rmd) · [Independent implementation](code/did_count.R). The algebra and derivatives concern this design. The numerical checks do not establish sampling coverage.

### Which units enter Equation 12?

Fix adoption cohort $c$, date $t\ge c$ and exposure $g$. The risk set consists of the adopters at $c$ and units still untreated at $t$. Let $W$ indicate membership in the adopting cohort, $H$ indicate exposure $g$ at $t$ and $\Delta Y$ measure change since the date before the first adoption in the study. Within a baseline profile $z$, define

$$
a_w(z)=P(W=w,H=1\mid z),\qquad
m_w(z)=E[\Delta Y\mid W=w,H=1,z].
$$

Both refer to the risk set. We [factor each joint probability](oracle-clt/ProfileInference/SpatialCohort.lean) into a cohort probability and a conditional exposure probability. We assume the exposure mapping captures the relevant spillovers and the baseline precedes both adoption and spillovers. At the chosen exposure, an untreated unit may already experience a spillover. Suppose the mean untreated change for the adopting cohort agrees with that of each later cohort at the same profile and exposure. [`pooledMean`](oracle-clt/ProfileInference/SpatialLaw.lean) combines the eligible controls. With positive joint probabilities, [`notYetIdentifies`](oracle-clt/ProfileInference/SpatialIdentify.lean) then gives the conditional direct effect $m_1(z)-m_0(z)$.

Theorem [`eq12`](oracle-clt/ProfileInference/SpatialProfile.lean) makes the outer average explicit. We average these conditional effects over the profiles of **all units in the risk set**. Restricting that average to exposed treated units changes the profile weights.

Write $q_w$ and $f_w$ for the fitted joint probabilities and fitted changes. The score subtracts the control contribution from the treated contribution, with

$$
S_w=f_w+\frac{\mathbf{1}\{W=w,H=1\}}{q_w}(\Delta Y-f_w).
$$

Theorem [`scoreGap`](oracle-clt/ProfileInference/SpatialScore.lean) separates the difference in untreated trends from the two prediction errors. Each arm contributes $(a_w-q_w)(m_w-f_w)/q_w$ with its own sign. Either a correct joint probability or a correct regression suffices in each arm. For the expected arm score to be insensitive to every first-order perturbation of its two inputs, [`orthogonal`](oracle-clt/ProfileInference/SpatialGradient.lean) requires both to be correct.

[`consistent`](oracle-clt/ProfileInference/SpatialFitted.lean) gives consistency on finite record and profile spaces when empirical frequencies converge and fitted values converge to valid limits satisfying this arm condition. [`blockConsistency`](oracle-clt/ProfileInference/SpatialSampling.lean) proves almost sure convergence for independent, identically distributed blocks of a common size with arbitrary dependence within blocks, assuming almost sure convergence of the fits. This does not establish a law of large numbers for a single connected spatial network.

With a fixed trimming threshold, [`stableRule`](oracle-clt/ProfileInference/SpatialStable.lean) requires limiting propensities away from both cutoffs. The fitted average then targets the retained profile distribution under the corresponding correctness conditions. Theorem [`trimmedGap`](oracle-clt/ProfileInference/SpatialTrim.lean) gives the difference from Equation 12 as the retained average of profile effects centered at the original target.

### Why the Brazil estimates differ

We ran the [R vignette](https://github.com/xiangao/didint/blob/7c411f4b21a24cc7b920708eb1b0a958c78a68b5/vignettes/brazil_amazon.Rmd) and the [Julia estimator](https://github.com/xiangao/DidInterference.jl/blob/f35933067d6254f59931f7d91fc963b2eb4794b0/src/did_int_staggered.jl) again on the same municipalities. We divide the area newly deforested by the forest area in 2007 and multiply by 100. We call exposure high if at least two neighbors are listed. How many municipalities were treated? We can count 34 listed in every year from 2008 through 2011 in the vignette. For the treated cohort the vignette uses all 36 first listed in 2008.

I used exactly the same IDs in R and Julia. In each treated regression we have to fit nine coefficients. Count the treated municipalities with low exposure and in three years we don’t even get nine.

| Year | Risk set | Retained | Treated at low exposure | Rank | R effect | Julia effect |
|---|---:|---:|---:|---:|---:|---:|
| 2008 | 453 | 302 | 10 | 9 | −2.925 | −2.925 |
| 2009 | 446 | 109 | 7 | 7 | −0.254 | −10.744 |
| 2010 | 446 | 186 | 8 | 8 | −0.285 | −0.235 |
| 2011 | 440 | 173 | 8 | 8 | 0.027 | 0.090 |

In 2009 the fitted changes on the seven training rows agree within $3\times10^{-12}$. The programs set different coefficients to zero. Their average predictions over all 109 retained municipalities differ by 10.490 percentage points. Substituting just the Julia treated predictions into the R score reproduces the discrepancy.

Let $X_T$ contain the treated training rows and let $\bar x$ be the mean covariate vector over all retained rows, including the intercept. Theorems [`uniqueOnTraining`](oracle-clt/ProfileInference/SpatialNull.lean) and [`uniqueEstimate`](oracle-clt/ProfileInference/SpatialRank.lean) give the exact criterion for a unique estimate.

$$
X_Tv=0\quad\Longrightarrow\quad \bar x^\top v=0.
$$

For each deficient year we found a vector with $X_Tv=0$ and $\bar x^\top v=1$ using exact rational arithmetic on the stored covariates. By [`arbitraryEstimate`](oracle-clt/ProfileInference/SpatialRank.lean), adding $s v$ to the treated coefficients preserves every training prediction and changes the estimate by $s$. The same ambiguity carries through any positive weight on that year. It concerns these sample regressions. The population identification argument is separate.

The low-exposure average is $-1.2460$ in R and $-2.7048$ in Julia. Reversing the covariate order in R gives $-1.4644$. At high exposure the regressions have full rank and both averages round to $0.0083$. [Xu (2026), pp. 61–62](https://doi.org/10.1257/pandp.20261108) reports $-1.11$ and $-0.83$ respectively. The vignette also differs in its outcome denominator and trimming. In 2009 the paper's lower cutoff on treatment propensity alone would retain 338 units using the package's predictions. The package applies two cutoffs to each of three propensities and retains 109.

Both programs weight years by retained size. We matched the 770 year-specific observations to 307 municipalities and reproduced the reported standard errors. Theorems [`fixedDerivative` and `movingDerivative`](oracle-clt/ProfileInference/SpatialAggregate.lean) distinguish fixed aggregation weights from recomputing them as a municipality's weight changes. Both calculations hold scores and inclusion fixed. Neither resolves the regression ambiguity or establishes spatial coverage.

[Reproduction and checks](output/chapter12-spatial.md) · [R notebook](report/chapter12-spatial.Rmd) · [R calculations](code/did_spatial.R) · [Julia comparison](code/did_spatial.jl).

### Can a lead reflect effects after adoption?

Yes. In Equation 13 let three equally sized groups adopt in period 2, adopt in period 3 or never adopt. We observe all three groups in periods 1 through 3. Every untreated outcome is zero. The two effects at adoption are $A$ and $B$. The early group's total effect one period later is $L$. We fit group and period indicators and event times $-2,0,1$. We omit $-1$.

$$
\widehat b_{-2}=\frac{2}{5}(A-B).
$$

If $A=1$ and $B=2$, the fitted lead is $-0.4$ even though neither group responds before adoption. Changing $L$ from 1.1 to 10 leaves the lead unchanged. [Lean verifies a minimizer and the lead in every minimizer](oracle-clt/ProfileInference/EventExample.lean). R reproduces all eight coefficients. Replicating every cell equally often leaves the lead unchanged.

To see why this happens, take weights $w$ in the regressor span that give one on the chosen column and zero on every other column. [Least squares](oracle-clt/ProfileInference/EventWeights.lean) gives $\widehat b_k=\sum_i w_iY_i$, where $i$ indexes rows. Suppose the untreated outcome is a fitted baseline plus $u_i$. The design can represent the baseline and a common event path $T$. If row $i$ has event time $j_i$ and actual total effect $T_{i,j_i}$, [pairedProjection](oracle-clt/ProfileInference/EventStatic.lean) gives

$$
\widehat b_k-T_k=\sum_i w_i u_i+
\sum_{i\ \mathrm{exposed}} w_i(T_{i,j_i}-T_{j_i}).
$$

How did we get a lead of −0.4 above? In the second term we can pick up effects at other horizons. If everybody has the same path we get zero for this term. For the first term we get zero in expectation if we center the untreated errors given the design.

Under a common path we prove [consistency for fixed designs and finite error laws](oracle-clt/ProfileInference/EventVariance.lean). We require bounded second moments, zero cross-unit error moments and $\sum_g(\sum_{i\in g}|w_i|)^2\to0$, with $g$ indexing units. The [exact variance](oracle-clt/ProfileInference/EventSerial.lean) includes every within-unit covariance. For two independent units observed twice with unit error variances and serial correlation $c$, the variance of the difference in changes is $4(1-c)$. Ignoring correlation gives 4.

Timing can also select on past outcomes. Treat the unit with baseline 1 and leave the unit with baseline $-1$ untreated. If untreated follow-up equals a common drift plus $r$ times baseline, the contrast is $\delta+2(r-1)$. Selection occurs even at $r=1$, when the two untreated changes agree. Clustering cannot remove the error at other values of $r$.

### Which persistence parameter does the path identify?

In Equations 14 and 15 write $r=\rho_Y$ and $d=\rho_\delta$. Hold fixed the pre-adoption outcome, intercept, covariates and shocks. [Subtracting the two paths](oracle-clt/ProfileInference/EventPath.lean) gives

$$
T_k=\sum_{j=0}^k r^{k-j}\delta_j,\qquad
\delta_{k+1}=T_{k+1}-rT_k.
$$

For a permanent nonzero increment $a$ and $0<r<1$, [the absolute gap](oracle-clt/ProfileInference/EventHorizon.lean) between $T_k$ and $a$ increases strictly. The total tends to $a/(1-r)$. For changing increments, knowing $r$ recovers each increment by subtraction.

With the same initial increment and subsequent innovations, [exchanging $r$ and $d$](oracle-clt/ProfileInference/EventImpulse.lean) leaves every total unchanged while both recursions operate. Start at one with zero innovations. The pairs $(0.5,0.6)$ and $(0.6,0.5)$ both give totals $1,1.1,0.91$. The next increments after adoption are 0.6 and 0.5. Even the full sequence of totals alone cannot label these two roots. This comparison leaves out information in untreated outcomes.

Both packages stop adding increments after horizon $J$. If $T_J\ne0$ and covariates remain fixed, [the next total identifies $r$](oracle-clt/ProfileInference/EventWindow.lean) through $T_{J+1}/T_J$. For $J=2$ the next totals in our example are 0.455 and 0.546. With zero later innovations, a nonzero impact and $J\ge1$, we also recover $d$ from the first two increments.

### How much persists through feedback?

The packages fit one covariate using a constant, lagged outcome and lagged covariate. They omit a separate treatment regressor in this equation. Let $Z_k$ be the difference in covariates and $T_k$ the difference in outcomes for two paths with common initial values, types and shocks. With covariate slopes $g,h$ and outcome slope $\beta$, [the paired recursion](oracle-clt/ProfileInference/EventFeedback.lean) is

$$
Z_{k+1}=gT_k+hZ_k,\qquad
T_{k+1}=rT_k+\delta_{k+1}+\beta Z_{k+1}.
$$

The direct component propagates the increments at fixed covariates. The indirect component propagates every earlier covariate response as well as the current response. After the cutoff, $(T_{J+1}-\beta Z_{J+1})/T_J$ recovers $r$ when $T_J\ne0$.

We simulated 600 units at eight dates with two adoption cohorts and a never-treated group. We fitted both equations in R. To check the decomposition, we drew 1,000 paired paths with adoption at date 3 or no adoption. Each call to `simulate_counterfactual` returns one panel. We reused draws across calls and removed the lagged outcome from the covariate rule for the direct comparison.

| Date | Mean increment | Direct | Indirect | Total |
|---:|---:|---:|---:|---:|
| 3 | 0.9342 | 0.9342 | 0.0000 | 0.9342 |
| 4 | 0.6212 | 1.1088 | 0.0962 | 1.2050 |
| 5 | 0.4141 | 0.9928 | 0.2221 | 1.2150 |
| 6 | 0 | 0.5182 | 0.3264 | 0.8446 |

At date 6 the ratio of successive totals is 0.69519. Adjusting for the covariate change gives 0.52193, the fitted outcome lag. Julia reproduced the feedback regression on the same data. Both simulators satisfied the paired recursions to within $3\times10^{-15}$ on the draws checked.

In [Botosaru and Liu (2026), pp. 71–73](https://doi.org/10.1257/pandp.20261110), homogeneous feedback means that the covariate law given observed history is common across latent types. Its [likelihood factor](oracle-clt/ProfileInference/EventLikelihood.lean) comes outside the integral over types and cancels in posterior ratios when positive. With finite support we [recover the adjustment law](oracle-clt/ProfileInference/EventPosterior.lean) by marginalizing the next outcome at histories of positive probability. Sequential outcome factors need care. If a future covariate copies a fair binary outcome with probability $3/4$, observing a one raises the earlier outcome's probability of one from $1/2$ to $3/4$.

The feedback calculations use the packages’ common Gaussian prior and linear adjustment rule. We examine the working likelihood and prediction risk below.

[Calculations](output/chapter12-dynamics.md) · [R notebook](report/chapter12-dynamics.Rmd) · [R calculations](code/did_dynamic.R) · [Julia comparison](code/did_dynamic.jl).

### When does the working likelihood recover the common parameters?

For the prior in the paragraph after Equation 15 we first want to estimate the parameters common to everybody. Then we want to know how well we can predict each person’s own latent coefficients. We need different information for the two questions.

For the first claim, write $e_t(\theta)$ for the residual after predicting date $t$ from preceding outcomes and the observed design. This is a linear prediction. Let $v_t(\theta)>0$ be its working variance. Within a timing stratum, [the Cholesky calculation](oracle-clt/ProfileInference/QMLCholesky.lean) gives twice the negative Gaussian log likelihood up to a constant,

$$
\sum_t \left\{\log v_t(\theta)+
\frac{e_t(\theta)^2}{v_t(\theta)}\right\}.
$$

Suppose at the truth the residual is orthogonal to every change we can make in the prediction. Change the prediction and the expected squared residual goes up by the mean square of the change. Now suppose the second moment of the residual equals the working variance. This [minimizes the variance term](oracle-clt/ProfileInference/QMLVariance.lean). [Equality](oracle-clt/ProfileInference/QMLPopulation.lean) requires us to get the same variances and the same predictions in mean square. Where did we use normality of the prior? We didn’t.

To get [strong consistency](oracle-clt/ProfileInference/QMLConsistency.lean) we draw the units independently from the same distribution. We have finitely many dates and finitely many timing strata, each of positive probability. We need finite second moments of the features. On a compact metric parameter space we take the prediction coefficients and the positive variances to be continuous. We need the predictions and variances together to identify the parameter. How well do we have to fit? Compare the average loss at our estimate to the average loss at the truth. We can allow the first to exceed the second by an amount going to zero almost surely. Seeing the word converged after a local optimization won’t tell us this. We [express the criterion](oracle-clt/ProfileInference/QMLSample.lean) in terms of [sample second moments](oracle-clt/ProfileInference/QMLMoments.lean) and use the strong law and [compactness](oracle-clt/ProfileInference/QMLCompact.lean). We give [sufficient orthogonality conditions](oracle-clt/ProfileInference/QMLInnovation.lean) in terms of the innovations.

Here is a design where the moments identify all nine parameters in the common-prior model. We observe four dates and adoption at date 3. The baseline varies independently of the intercept, impact and shocks. The slope of the first outcome on baseline identifies $r$. Write $Z_t=Y_t-rY_{t-1}$. After subtracting the first date's mean, the means at dates 3 and 4 identify the mean impact and its product with $d$. A nonzero mean impact identifies $d$. The first two dates separate the intercept and outcome variances. Covariances with date 3 recover the intercept-impact covariance, leaving the two post-adoption variances to identify the impact and innovation variances. [Lean verifies the inverse map](oracle-clt/ProfileInference/QMLIdentify.lean) under the stated moment equations.

### Does Gaussian shrinkage attain the oracle risk?

For known Gaussian parameters the [posterior mean](oracle-clt/ProfileInference/QMLPosterior.lean) of a latent quantity $L$ given the outcome vector is

$$
E[L\mid Y]=E[L]+\operatorname{Cov}(L,Y)
\operatorname{Var}(Y)^{-1}(Y-E[Y]).
$$

Solve the covariance equations and the error in prediction has zero correlation with each outcome. [Joint Gaussianity gives independence](oracle-clt/ProfileInference/QMLGaussian.lean). Now predict the impact and the innovations. In R we add them up. In Julia we do this recursively. We get the same [trajectory](oracle-clt/ProfileInference/QMLTrajectory.lean).

For any prior the [excess squared-error risk](oracle-clt/ProfileInference/QMLRisk.lean) of our fitted prediction is its mean squared difference from the true posterior mean. We can even include the person we want to predict for in the estimation sample. With finite second moments and continuous affine coefficients on a compact parameter space, [almost sure parameter convergence](oracle-clt/ProfileInference/QMLPlugIn.lean) gives convergence of the risk for a fixed person. What it converges to depends on which prediction rule we approach. With an exchangeable fit we get the same risk if we average over people, i.e., the average compound risk.

We check this distinction in the four-date model with $r=0.4$ and $d=0.5$. Baselines are standard normal. The centered intercept and calendar shocks are independent Gaussian draws with variance $11/14$. The independent Gaussian increment innovation has variance $11/28$. The impact is $1+B$, with $B$ equally likely to be $-1$ or $1$, independent of the other inputs. Subtract the mean increment from $Z$ to get $W=Z-(0,0,1,1/2)'$. The [precision calculation](oracle-clt/ProfileInference/QMLFour.lean) leaves one [sufficient signal](oracle-clt/ProfileInference/QMLSignal.lean),

$$
S=\frac{-4W_1-4W_2+10W_3+2W_4}{11},
\qquad S\mid B\sim N(B,1).
$$

The Gaussian rule predicts $B$ by $S/2$. The true posterior mean is $\tanh S$. Both use [Tweedie's formula](oracle-clt/ProfileInference/QMLTweedie.lean), with different marginal densities. For any affine rule [Lean gives the exact risk](oracle-clt/ProfileInference/QMLBinary.lean),

$$
E[(aS+b-B)^2]=\frac12+2(a-1/2)^2+b^2.
$$

The [oracle risk](oracle-clt/ProfileInference/QMLOracle.lean) is strictly below $1/2$. Numerical integration gives 0.44960. Even with the population moments known, Gaussian shrinkage incurs 11.21% more squared error. [The normalized excess](oracle-clt/ProfileInference/QMLRatio.lean) stays positive when we add $N$ to the oracle compound risk in the denominator.

We want to predict the initial increment. In R we fit the common Gaussian prior and predict for the same units. We draw 40 independent panels at each size. I used the same panels for the two calculations so I report the Monte Carlo standard error of the paired difference in risks in the last column.

| Units | Mean fitted $r$ | Mean fitted $d$ | Fitted risk | Oracle risk | Difference | MCSE |
|---:|---:|---:|---:|---:|---:|---:|
| 500 | 0.4048 | 0.4947 | 0.5158 | 0.4497 | 0.0661 | 0.0031 |
| 5,000 | 0.3999 | 0.5024 | 0.5007 | 0.4483 | 0.0524 | 0.0007 |

Are we using the estimator in [Botosaru and Liu (2025), Theorem 3.2](https://arxiv.org/pdf/2509.13698#page=17)? There they estimate a density for the latent coefficient vector leaving one unit out and use truncation. Here we use Gaussian shrinkage as in the packages and look at just the impact coordinate. We leave open their uniform result for Equation 8 and the full structural identification argument.

### What changes if the intercept depends on baseline?

Equation 6 in the paper allows the prior mean to depend on the baseline. The two packages fit one prior mean. Set $\alpha=0.6Y_0+\xi$, where $\xi$ has the original intercept distribution. At $r=0.4$ the common-prior model can absorb the extra variance of $0.36$ into the intercept variance. The residual remains correlated with the baseline.

Holding those pooled moments fixed, the [slope of the population criterion](oracle-clt/ProfileInference/QMLShift.lean) at the true lag is $-22737/50525$. This uses [the lag and residual cross moments](oracle-clt/ProfileInference/QMLBaseline.lean) in the four-date design. Raising the lag from 0.40 to 0.41 lowers twice the expected negative log likelihood by 0.00399 per unit. The failure arises from omitting a conditional mean term. The preceding binary example with an independent baseline preserved the required moments.

### Numerical checks on the two implementations

We reconstructed the likelihood from successive linear regressions and the predictions from a direct covariance solve. The checks include the packages' $10^{-10}$ diagonal adjustment. The population proofs use the unadjusted moments.

On one binary panel of 5,000 units, Julia's BFGS line search failed a finiteness check. The original code converged on the first 500 units. On all 5,000, an isolated copy minimizing average loss converged. Division by sample size preserves objective rankings and changes the optimizer's gradient scale. With tighter R tolerances the largest difference from this Julia fit was $1.32\times10^{-6}$ across parameters and $4.89\times10^{-6}$ across posterior predictions. Neither package checkout changed.

[Reproduction and checks](output/chapter12-qml.md) · [R notebook](report/chapter12-qml.Rmd) · [Moment and risk calculations](code/did_qml.R) · [Julia comparison](code/did_qml.jl).

### Which standard errors survive a change in the impact distribution?

Suppose we misspecify the working prior as allowed in the estimation paragraph after Equation 15. We used first and second moments for consistency. Can we get the variance of the score from these? If the score is quadratic we need fourth moments too. Here we give conditions for a scalar version of the sandwich limit in [Botosaru and Liu (2025), Theorem 3.1](https://arxiv.org/pdf/2509.13698#page=16).

We retain the identification and loss conditions above. Units are independent and identically distributed. The feature vector $x_i$ has finite fourth moments. The prediction coefficients and positive variances are twice continuously differentiable in an unrestricted finite-dimensional parameterization. The compact set restricts the search. The fitted parameter is measurable and satisfies a separate accuracy condition on the average score.

Let $m_i$ list the products $x_{ij}x_{ik}$. Write $\mu=E[m_i]$. The [unit loss](oracle-clt/ProfileInference/ScoreLoss.lean) is linear in $m_i$. Its gradient is $s_i(b)=F(b)m_i$. The [population minimum](oracle-clt/ProfileInference/ScoreGradient.lean) gives $F(\theta)\mu=0$. We require
$$
\sqrt n\,\|F(\hat\theta)\bar m\|\ \xrightarrow{p}\ 0,\qquad
H=\left.\frac{\partial F(b)\mu}{\partial b'}\right|_{b=\theta}
\quad\text{nonsingular}.
$$
A small change in the objective alone does not imply this score condition.

For a continuously differentiable scalar contrast $c$, the [first-order expansion](oracle-clt/ProfileInference/ScoreRemainder.lean) is
$$
\sqrt n\{c(\hat\theta)-c(\theta)\}
=\frac{1}{\sqrt n}\sum_{i=1}^n\psi_i+o_p(1),
\qquad
\psi_i=-\nabla c(\theta)'H^{-1}s_i(\theta).
$$
The [normal limit](oracle-clt/ProfileInference/ScoreInterval.lean) has variance $V=E[\psi_i^2]$. Each score uses the whole panel of one unit. We evaluate the gradient, Hessian and scores at the fit and replace $\mu$ with $\bar m$. The [estimated variance](oracle-clt/ProfileInference/ScoreVariance.lean) $\widehat V=n^{-1}\sum_i\hat\psi_i^2$ converges almost surely to $V$. For $V>0$, [Panel.coverage](oracle-clt/ProfileInference/ScorePanel.lean) proves that the interval with half-width $z\sqrt{\widehat V/n}$ has limiting coverage $2\Phi(z)-1$ for $z\geq0$.

### Why does only one variance change here?

Return to four dates with an independent baseline and impact $\delta_0=1+Z$. Replace a standard normal $Z$ by a fair sign. Write $x=x_0+d_*Z$, where $d_*$ is the fixed loading vector and $x_0$ is independent of $Z$. The influence has the form $a(x_0)+b(x_0)Z+qZ^2$. The first three moments of $Z$ agree across designs. Its fourth moment falls by two. Hence the [change in variance](oracle-clt/ProfileInference/ScoreAdjustment.lean) is $-2q^2$.

To find $q$, let $v$ denote the impact variance. Changing $v$ from one to $1+t$ adds $t d_*d_*'$ to the feature second moments. Suppose the population score remains zero along a differentiable parameter path for this change. [Differentiating that identity](oracle-clt/ProfileInference/ScorePath.lean) gives $q=dc/dv$ along the path. Here the other eight natural parameters stay fixed. The variance of $\sqrt n(\hat v-v)$ falls by two. The limiting variances of both persistence estimates stay fixed, even though we estimate all nine parameters together.

We checked the Gaussian information equality and the derivative along the variance path numerically at the four-date population parameters. We take the path and moment conditions as given in Lean. We haven’t checked the stopping rule mathematically or proved the full structural result in the paper.

We simulated 2,000 pairs of 5,000-unit panels. With $r=0.4$, $d=0.5$ and the [same innovation variances as above](output/chapter12-sandwich.md), each pair shared the baseline, intercept and shocks. We used a standard normal draw and its sign for the two centered impact laws. We fitted all nine parameters by Gaussian quasi-likelihood. The table gives the limiting standard deviation of $\sqrt n(\hat v-v)$ and empirical coverage of the two intervals for $v$.

| Impact law | Limiting SD | Model coverage | Sandwich coverage |
|:---|---:|---:|---:|
| Gaussian | 3.481 | 95.35% | 95.45% |
| Binary | 3.181 | 96.90% | 95.15% |

Both intervals target 95 percent. The model interval uses the inverse Hessian. In the binary design its limiting coverage is 96.80 percent. The paired Monte Carlo standard error of the coverage difference was 0.29 percentage points. In a separate binary fit, our differentiated Hessian reproduced all nine `tvhte` standard errors within $3\times10^{-8}$. For $v$ the package reported 0.0496 and the sandwich gave 0.0458.

[Derivation and simulation](output/chapter12-sandwich.md) · [R notebook](report/chapter12-sandwich.Rmd) · [R calculations](code/did_sandwich.R) · [Differentiated likelihood](code/did_sandwich.cpp).

### Which regressions give DiD, synthetic control and synthetic DiD?

Equations 16–18 use a balanced panel with treatment $W_{it}=G_iP_t$. The binary variables mark treated units and post-treatment dates. Hold the nonnegative weights $w_i v_t$ fixed. Each arm and each period group must have positive total weight. Individual weights can be zero.

Let $D_t$ be the weighted treated mean minus the weighted donor mean at date $t$. Write $B$ and $A$ for its weighted pre and post means. We normalize within each of the four groups. [Rescaling any group](oracle-clt/ProfileInference/SynthScale.lean) preserves the coefficient.

| Equation | Unit effects | Date effects | Weights | Coefficient |
|---|:---:|:---:|---|---:|
| 16. DiD | Yes | Yes | Equal | $A-B$ |
| 17. Synthetic control | No | Yes | Unit | $A$ |
| 18. Synthetic DiD | Yes | Yes | Unit and date | $A-B$ |

To see why, take weighted means $\bar G$ and $\bar P$ over units and dates. Removing date effects from treatment leaves $(G_i-\bar G)P_t$. Removing unit effects as well gives $(G_i-\bar G)(P_t-\bar P)$. Call the appropriate residual $R_{it}$. [Lean constructs the fixed effects](oracle-clt/ProfileInference/SynthProjection.lean) for every candidate coefficient and [computes the residual score](oracle-clt/ProfileInference/SynthBlock.lean). After minimizing over the fixed effects the loss is

$$
L(\tau)=L(\hat\tau)+
\left(\sum_{i,t} w_i v_t R_{it}^2\right)(\tau-\hat\tau)^2.
$$

The multiplier is positive. The [minimizing coefficient is unique](oracle-clt/ProfileInference/SynthObjective.lean) even if the fixed effects are not. For [synthetic control](oracle-clt/ProfileInference/SynthBook.lean) the pre-treatment observations enter the choice of donor weights. They drop out of the coefficient once those weights are fixed.

### What matched California before the tax?

Take the 39 states in the book. We observe annual cigarette sales in packs per capita. California raised the tax in 1989 so we have 1970–1988 before and 1989–2000 after. We reconstructed this panel and fitted each weighted regression again.

| Estimator | Post gap | Gap subtracted | Estimate |
|---|---:|---:|---:|
| DiD | −41.708 | −14.359 | −27.349 |
| Synthetic control | −19.620 | 0 | −19.620 |
| Synthetic DiD | −40.956 | −25.352 | −15.604 |

Synthetic DiD selected donors whose pre-treatment sales averaged 24.84 packs above California's. For synthetic control the difference was 0.10. After removing each series' mean gap, the pre-treatment root mean squared discrepancies were 1.73 and 1.66 packs respectively. The two donor series tracked changes about equally well. The distinction matters for the description after chunk `did17`. The synthetic DiD estimate measures a change in a large gap.

![Annual differences between California and its donors. The lower panel subtracts the adjustment in the table.](saved_figs/chapter12-synthetic.png)

### How accurate were the fitted weights?

We examined `synthdid` 0.0.9 at `70c1ce3` without covariates. For donor weights the response is California's pre-treatment trajectory. For date weights it is each donor's average post-treatment sales. Synthetic DiD [fits an intercept](oracle-clt/ProfileInference/SynthWeights.lean) in both regressions. Synthetic control omits it. After centering when required, the problem is

$$
\min_{x\geq0,\ \mathbf{1}'x=1}
\|Ax-b\|^2+\eta\|x\|^2.
$$

For $g=A'(Ax-b)+\eta x$, a feasible $x$ is the [unique optimum](oracle-clt/ProfileInference/SynthKKT.lean) when $\eta>0$ and every positive coordinate has $g_i=\min_j g_j$. At any feasible iterate $2(x'g-\min_j g_j)$ bounds the excess loss. Lean verifies the [Frank–Wolfe step](oracle-clt/ProfileInference/SynthStep.lean) and [relates one step's decrease to the remaining loss](oracle-clt/ProfileInference/SynthDescent.lean).

Our independent iteration reproduced all three weight vectors within $2\times10^{-13}$. Both donor fits reached 10,000 iterations after the initial sparsification. We solved for the positive weights and checked every optimality inequality in rational arithmetic for the numerical inputs to the three programs. The resulting synthetic control estimate was −19.514 instead of −19.620. Synthetic DiD moved from −15.604 to −15.605.

### What can one treated state tell us?

In this package revision, `summary()` calls the bootstrap by default and the jackknife with `fast=TRUE`. The paragraph after `did14` describes the jackknife as the default. Both methods return a missing value. The code skips the bootstrap with one treated state. Deleting California in the jackknife leaves the treated group empty.

To reproduce the placebo standard error of 8.368 set the seed to 12345. Pick one of the 38 control states and pretend we treated it. Use the other 37 for donors. I got the same standard error using 200 such draws. This calculation is for synthetic DiD. The normal interval goes from −32.01 to 0.80 packs.

For a separate test, suppose the policy has no effect anywhere and the treated label is uniform conditional on the panel. We refitted the full procedure with each of the 39 states treated in turn. The two-sided probability is the fraction with an absolute statistic at least as large as California's. [Lean proves the rejection bound](oracle-clt/ProfileInference/SynthRank.lean) including ties. Only Rhode Island exceeded California for synthetic DiD, giving $2/39=0.0513$. For the difference between synthetic DiD and DiD, we recomputed both estimates within each assignment and obtained $14/39$. These tests require a justification for uniform assignment. The regression identities alone give none.

[Calculations and package checks](output/chapter12-synthetic.md) · [R notebook](report/chapter12-synthetic.Rmd) · [Regression, optimization and assignment checks](code/did_synthetic.R).

## Chapter 13. Continuous-dose difference-in-differences

[Lean source](CausalEconometricsLean/DoseDiD.lean). Take the people who chose dose 2. What would they have gained from going from dose 1 to dose 2? We get 2 in the three-group example. Do the same for the treated population as a whole and we get 1. We satisfied the diagonal restrictions exactly. In diagonalContrast we separate the change with dose within a group from selection on gains when we compare groups at their own doses. For finitely many groups we show in strongTrends that with both ordinary and strong parallel trends we can identify the average effect of each dose on the treated population. For a differentiable gain surface, diagonalSlope shows that the slope of the own-dose curve adds the derivative across groups at fixed dose to the derivative across doses within a fixed group. Theorem populationStrongTrends extends identification to an arbitrary distribution of treated groups with integrable gains. It imposes the untreated trend restriction both almost everywhere and at the target dose, which matters when that single dose has probability zero. For the Walmart application, exposureAggregation shows that the overall slope weights each exposure year by the number of treated counties still observed at that exposure. Entry includes all 893 adopting counties, while year 13 includes only the 69 counties in the 1986 cohort. Rerunning the two 105-slope regressions from the chapter source reproduced the overall log-employment slopes per additional store of 0.03860 (county-clustered SE 0.00505) without cohort trends and 0.01564 (SE 0.00455) with cohort trends. Rerunning the pretrend regression gives −0.1891 log points (SE 0.0381) twenty years before entry relative to the year before entry. The first-entry estimate is 0.0248. The [covariance check](#which-covariance-belongs-to-first-entry) explains why the original confidence sets change when we match the standard errors to the event-time averages. Theorem trendExtrapolation verifies the interpretation of the restriction: if the annual change in the differential trend shifts by at most M each year, its level at step k differs from a line through the first two levels by at most M times k(k−1)/2. At M = 0 the trend follows that line exactly. Theorem trendExtrapolationSharp shows that this bound is attained at every horizon when the slope increases by M each year. For example, if M = 0.01, a trend can depart from the line by 0.15 log points five years after the second observed level (k = 6). We analyze coverage below.

Theorem `limitedSelectionRegression` derives the staggered regression mean in the displayed equation for expected outcomes conditional on the treatment path for a finite population within a given cohort, date and treatment path. Suppose the outcome shock averages to zero on that path and each treatment slope averages to its cohort-specific value for that date. Then mean employment on the path equals the time effect plus the path’s mean unit effect plus the observed doses times those cohort slopes. The unit effect may differ across paths. This shows where limited selection enters the regression and leaves its plausibility for the Walmart data as an empirical judgment.

Theorem `linearDoseProjection` clarifies what a two-period linear slope summarizes after removing the untreated trend. If the effect is constrained to zero at zero dose, each dose group’s gain per unit enters the fitted slope with weight proportional to its population share times its squared dose. For three equally likely doses 1, 2 and 3 with gain $d^2$, R gives a through-origin slope of $18/7$. The mean gain per unit is 2 and the mean derivative is 4. These numbers concern the two-period projection. The Walmart panel weights are calculated separately below.

Theorem `positiveDoseInterceptLoss` checks the comparison between a positive-dose indicator and a flexible dose-response curve. For three equally weighted doses 1, 2 and 3 with effects 1, 4 and 9, the best line among the positive doses has slope 4 and intercept −10/3. Its residual sum of squares is 2/3. An indicator allows a jump at entry, while a quadratic term fits these three effects exactly.

Theorem `storeSlopeLoadings` checks how the common-slope Walmart regression weights the first opening and later openings. If the first opening adds a and each further store adds b, the treatment contribution to the no-trend slope is 0.33302a + 0.66698b in this design. We obtained the coefficients by residualizing the store count against county and year effects. Although 79.67% of positive-store observations have exactly one store, that frequency does not determine either coefficient. Fitting a positive-store indicator and the number of stores beyond the first in the same county- and year-fixed-effects regression gives coefficients of 0.07618 and 0.01356 log points. Their difference (first minus additional) is 0.06262 with a county-clustered standard error of 0.01080. Combining the two coefficients with the design weights reproduces the restricted common slope of 0.03441203 to within 1e-10. These are descriptive regression contrasts. The chapter documents differential pre-entry employment trends. Adding the chapter’s 14 cohort-specific linear trends changes the first-opening coefficient to 0.00911 and the additional-store coefficient to 0.01023. The first-minus-additional difference is now −0.00112 with a county-clustered standard error of 0.00811. Residualizing the store count against those trends as well as the fixed effects gives the first-opening weight 0.21699. Weighting the two coefficients again reproduces the common slope, now 0.00999. The distinction between first and subsequent openings is sensitive to how untreated trends are modeled.

Theorem `marginalOpeningWeights` lets the increment differ for each successive store. For opening $k$, sum the residualized store count over county-years with at least $k$ stores and divide by its cross product with the original count. The resulting weights sum to one. In the no-trend specification, the first, second and third openings receive 33.30%, 21.77% and 13.33%. The thirteenth receives 0.10%. These are weights on hypothetical common opening-specific effects in the treatment contribution to the slope.

Why does the strong-trends counterexample use three positive dose groups? Theorem `twoGroupDoseSelection` proves that two groups with positive shares cannot give the same counterexample. At a fixed dose, the population mean minus the own-dose group's mean equals the other group's share times its difference from the own-dose group. If the own-dose mean equals the population mean at both doses, the two groups must agree at each dose. With three groups, the two other groups can differ in opposite directions and average out.

### What does the observed law identify at a continuous dose?

Equations 1–7 use the group choosing dose $g$ and an intervention setting dose $d$. We distinguish the two arguments even when they take the same value. Draw $G$ from a nonnegative dose law $\mu$ with positive mass both at zero and above zero. Conditional on $G=g$, draw the remaining characteristics from a probability kernel $K_g$. Let

$$
m(d,g)=E[Y_2(d)-Y_1(0)\mid G=g],\qquad
q(g)=m(g,g).
$$

The first outcome is unaffected by the intervention. The second observed outcome is $Y_2(G)$. Assume integrability of the observed change and the change at each fixed intervention. For any measurable dose set $S$, the [observed law](oracle-clt/ProfileInference/DoseLaw.lean) determines

$$
E[1\{G\in S\}\Delta Y]=\int_S q(g)\,d\mu(g).
$$

Consequently two models with the same observed law have the same $q$ almost everywhere. The untreated mean change $q(0)$ is determined at zero because that group has positive probability.

Under ordinary parallel trends, $m(0,g)=q(0)$ almost everywhere. The [own-dose effect](oracle-clt/ProfileInference/DoseTrends.lean) is then $q(g)-q(0)$. Strong parallel trends equate $q(d)$ with the mean change under intervention $d$ among all treated units. With both restrictions the [population effect](oracle-clt/ProfileInference/DoseIdentification.lean) equals $q(d)-q(0)$ for almost every treated dose.

For Equation 7, suppose $Y_2(d)-Y_2(0)=dB$ for all interventions on a common set of probability one. With an integrable slope and ordinary trends, [strong trends are equivalent](oracle-clt/ProfileInference/DoseLinear.lean) to

$$
E[B\mid G=g]=\delta=E[B\mid G>0]
$$

for almost every treated group. Equivalently $q(g)=q(0)+\delta g$ almost everywhere. Dividing by $g$ to recover the slope restriction requires a positive dose.

### What changes at a dose with zero probability?

A fixed dose with positive mass has an observed group mean. At a dose $d_0>0$ of zero mass, consider a zero baseline and gains $c\,1\{d=d_0\}$ for everyone. Both trends restrictions hold pointwise. The observed law is identical for every $c$, yet the effect at $d_0$ is $c$. [Lean proves this nonidentification result](oracle-clt/ProfileInference/DoseSpike.lean).

There is a second reason to use one joint model. For a diffuse positive dose distribution, $1\{g=d,\ d>0\}$ vanishes almost everywhere in $g$ for each fixed intervention $d$. Setting $d=g$ gives one for every treated group. Choosing conditional versions separately at each intervention can therefore change every value on the diagonal.

At a target $d>0$, let $S_h=\{g>0:|g-d|<h\}$ have positive probability for every $h>0$. Under ordinary trends,

$$
\lim_{h\downarrow0}\{E[\Delta Y\mid G\in S_h]-E[\Delta Y\mid G=0]\}
=ATT(d\mid d)
$$

if the own-dose effect is continuous at $d$. With both trends restrictions and continuity of $ATE$ at $d$, the [same limit](oracle-clt/ProfileInference/DoseWindow.lean) equals $ATE(d)$. Each argument uses continuity only of its target. Neither requires a positive density or a symmetric distribution of doses.

If this recovery holds throughout a neighborhood, the derivative of the recovered population curve equals $ATE'(d)$ wherever it exists. To interpret it as the [average of individual derivatives](oracle-clt/ProfileInference/DoseResponse.lean), we assume almost sure differentiability on a common neighborhood and a measurable derivative at the target, with an integrable bound on the nearby derivatives.

### Which slope can differ even under strong trends?

Say we draw half the people into the control group. For each of the others the dose is uniform between one and two. Set the outcome at baseline and the untreated outcome to zero. Take the following smooth gains

$$
F_{a,b}(d,g)=d+ad(g-d)+bd(g-d)
\left\{\frac1{12}+(d-1.5)(g-1.5)\right\}.
$$

The observed outcome is $g$ in every model. The mean and variance of the [treated dose distribution](oracle-clt/ProfileInference/DoseUniform.lean) are $1.5$ and $1/12$. Integrating over groups [cancels the term in $b$](oracle-clt/ProfileInference/DosePolynomial.lean), giving

$$
ATE(d)=d+ad(1.5-d).
$$

At dose 1.75 the observed curve has slope one. Under ordinary trends alone the population slope can be one or minus one. Take $a=0$ or $a=1$.

When $a=0$, strong trends hold for every $b$. The population slope is one. In the group choosing 1.5, the derivative with respect to the assigned dose at 1.5 is $1-b/8$. It can take [any real value](oracle-clt/ProfileInference/DoseSelection.lean) without changing the observed law.

![The population slopes on the left are evaluated at 1.75. The fixed-group slopes on the right are evaluated at 1.5.](saved_figs/chapter13-dose.png)

### How many observations enter a shrinking interval?

We estimate the comparison by subtracting the sample mean change among controls from the mean change inside $S_{h_n}$. We assume pairwise independent records from the same law, finite second moments of the change and a uniform bound on its conditional second moment in the shrinking intervals. We require

$$
h_n\longrightarrow0,\qquad n\,P(G\in S_{h_n})\longrightarrow\infty.
$$

We make the window narrower and narrower but on average we get more and more observations in it. We check the [centered sums](oracle-clt/ProfileInference/DoseSample.lean), the [random denominator](oracle-clt/ProfileInference/DoseBinLimit.lean) and the control mean in Lean. At a fixed dose in the support we get convergence in probability of the [sample comparison](oracle-clt/ProfileInference/DoseEstimator.lean) to the continuous target.

We simulated 2,000 samples from the uniform example. We drew a standard normal baseline and added a common trend of 0.3, the gain and an independent standard normal shock to obtain the second outcome. At dose 1.75 we used $h_n=n^{-1/3}$. The same estimate targets the own-dose effect of 1.75 in every model. The population effect under $a=1$ is 1.3125.

| Units | Mean count | Mean estimate | RMSE for own dose | RMSE for population, $a=1$ |
|---:|---:|---:|---:|---:|
| 500 | 62.9 | 1.7497 | 0.1404 | 0.4592 |
| 2,000 | 157.6 | 1.7481 | 0.0873 | 0.4443 |
| 8,000 | 399.5 | 1.7518 | 0.0524 | 0.4424 |
| 32,000 | 1,008.2 | 1.7502 | 0.0323 | 0.4389 |

The root mean squared error relative to the population effect stays close to the 0.4375 difference between the targets at the largest sample sizes. For comparison, using $h_n=1/n$ gives an expected count of one. The probability of an empty interval approaches $e^{-1}$.

[Proof examples and simulation](output/chapter13-dose.md) · [R notebook](report/chapter13-dose.Rmd) · [Calculations](code/dose_identification.R).

### When does the path identify the cohort slope?

Equations 8–12 allow a vector of doses. Let $G_i$ record the entry cohort, including a label for never-treated units. The [potential outcome model](oracle-clt/ProfileInference/StaggeredModel.lean) implies

$$
Y_{it}(v)-Y_{it}(w)=(v-w)B_{it}.
$$

When we subtract, the period effect, individual effect and error all drop out. We have zero dose before entry and for everybody who never enters. We assume integrability of the slopes, individual effects, errors and products of doses and slopes. By strict exogeneity we get mean zero for the error given the whole dose path, the individual effect and the slopes. Average again and we get zero given just the path.

Assume the cohort is known from the path. Limited selection says that conditioning on the whole path gives the same mean slope as conditioning on the cohort. The condition holds automatically when the cohort also determines the path. On each positive-probability cohort the resulting slope is $\delta_{gt}=E[B_{it}\mid G_i=g]$. Pulling the observed dose out of the conditional expectation gives

$$
E[Y_{it}\mid W_i]=A_i+\gamma_t+W_{it}\delta_{G_i,t},
\qquad A_i=E[C_i\mid W_i].
$$

This equality holds almost surely, including for continuously distributed paths. Only the active cohort and date can contribute a slope to a row. The [panel result](oracle-clt/ProfileInference/StaggeredPanel.lean) gives a common set of probability one for all dates.

For an integrable scalar dose, the mean gain relative to zero at the doses actually received is $E[W_{it}\mid G_i=g]\delta_{gt}$. In the 1990 cohort, the estimated effect of one store in 1999 is 0.02662 log points without trends. The average count was 1.746, so the fitted mean gain at the observed counts is 0.04648. Equation 13 averages the per-store slopes.

### Which cohort slopes can we estimate?

Take a balanced panel with a never-treated unit and a common pre-period. For the specification with cohort trends, take two common pre-periods at distinct dates. Stack the dose rows from cohort $g$ at date $t$ in $X_{gt}$. The [rank criterion](oracle-clt/ProfileInference/StaggeredRank.lean) is exact under these conditions. All cohort-period coefficients are unique if and only if

$$
X_{gt}v=0\ \Longrightarrow\ v=0
\quad\text{in every active cell.}
$$

Suppose we have two sets of coefficients giving exactly the same predictions. Subtract the prediction for the never treated unit from the prediction for each unit. The difference across fits in the untreated part of this comparison is constant over time, or linear if we include cohort trends. It is zero in the common pre-periods. So it is zero for all periods. Now we have a separate equation for the difference in slopes in each cell. Conversely we can add a nonzero vector in a cell’s null space to its slopes without changing any prediction. [A one-cohort example](oracle-clt/ProfileInference/StaggeredSupport.lean) shows what can happen if we all enter together. The time effect can absorb the dose.

A scalar slope needs one nonzero dose in each cell. With both $w$ and $w^2$, we need two distinct nonzero counts in each cell. The determinant for two counts $u,v$ is $uv(v-u)$. All 105 Walmart cells support a scalar slope. Three cells have only one store per county.

| First opening | Year | Counties |
|---:|---:|---:|
| 1997 | 1997 | 26 |
| 1997 | 1998 | 26 |
| 1998 | 1998 | 23 |

In those cells $w=w^2=1$. Only the sum of the two coefficients is identified. The quadratic design has rank 207 out of 210 with or without trends.

[Least squares](oracle-clt/ProfileInference/StaggeredFit.lean) gives us a linear solution. We may normalize the intercepts in several ways and we will get the same fitted values. With the rank condition we will also get the same slopes. For [unbiasedness](oracle-clt/ProfileInference/StaggeredMean.lean) given the realized design why do we need an additional assumption? So far we have conditioned on the unit’s own path. We have to assume that learning the other paths doesn’t change its conditional mean. If we include cohort trends we need the mean specification with a linear trend for each cohort.

### How much of the slope change comes from fitted trends?

Write $L_0$ for the linear map from outcomes to slopes without cohort trends and $\widehat h$ for the fitted cohort trend component of the expanded regression. Holding those trends fixed gives a least-squares problem for $Y-\widehat h$. Thus the [change in slopes](oracle-clt/ProfileInference/StaggeredTrend.lean) satisfies

$$
\widehat\delta_0-\widehat\delta_1
=L_0Y-L_0(Y-\widehat h)=L_0\widehat h.
$$

We regressed the fitted trends on the original design. Across all 105 cells the largest absolute discrepancy from the observed slope change was $1.81\times10^{-14}$ or less. The projected trend explains 0.02296 log points of the overall difference. At exposure 13 it has the opposite sign. Both fits use post-entry outcomes, so the decomposition cannot tell us which untreated trend would have continued.

| Exposure | County-years | Without trends (SE) | With trends (SE) | Projected trend |
|---|---:|---:|---:|---:|
| Entry | 893 | 0.02907 (0.00409) | 0.00492 (0.00332) | 0.02415 |
| Year 13 | 69 | 0.08949 (0.02096) | 0.09254 (0.03017) | −0.00304 |
| Overall | 7,880 | 0.03860 (0.00505) | 0.01564 (0.00455) | 0.02296 |

### What do the exposure weights count?

For a set $S$ of cohort-period cells containing observations, [Equation 13](oracle-clt/ProfileInference/StaggeredExposure.lean) has the following interpretation, coordinate by coordinate.

$$
\sum_{(g,t)\in S}\frac{N_g\widehat\delta_{gt}}{\sum_{(h,s)\in S}N_h}
=\frac{\sum_{(g,t)\in S}\sum_{i:G_i=g}\widehat\delta_{gt}}
       {\sum_{(g,t)\in S}N_g}.
$$

Each eligible county-year appears exactly once. At exposure $e$ we select $t=g+e$, so each eligible county enters once. Across all cells each county enters once per post-entry year.

For a contrast with weights $a$ and county contributions $v_i$, the [cluster calculation](oracle-clt/ProfileInference/StaggeredCluster.lean) gives

$$
a^\top\left(\sum_i v_i v_i^\top\right)a
=\sum_i(a^\top v_i)^2.
$$

With true disturbances, the expected sum of squared contributions gives the sampling variance if the second moments exist and cross-county products have mean zero. With fitted residuals, the identity gives two ways to compute the variance estimate before the common finite-sample correction. We checked both against the book's county-clustered results. Independent QR fits reproduced every slope, covariance entry, aggregate and standard error to within $3\times10^{-13}$.

The calculation alone gives no coverage guarantee. In a [two-county, two-date panel](oracle-clt/ProfileInference/StaggeredSaturated.lean) one county opens a store in the second period. Only its second outcome varies, taking values $-1$ and $1$ with equal probabilities. The unique slope has variance one. The regression fits every outcome exactly, so the residual-based sum of squares is always zero.

[Walmart calculations](output/chapter13-staggered.md) · [R notebook](report/chapter13-staggered.Rmd) · [Regression and rank checks](code/dose_staggered.R).

### When do the two pretrend regressions agree?

Suppose we want a lead as in the paragraph after Equation 13. We can drop all the treated observations. Or we can keep everybody and interact the dose with cohort and date after entry. Both times we include unit and time effects and a lead for each cohort and each pre-entry year except the last.

We use a balanced panel with a never-treated group. Each cohort has observations, a reference date $b_g=g-1$ and at least one earlier date. The [untreated sample](oracle-clt/ProfileInference/StaggeredLeadDesign.lean) consists of never-treated and pre-entry rows. This agrees with selecting zero doses in the Walmart panel. If the dose can return to zero after entry the two samples can differ.

Write $0$ for the never-treated group. At date $s<b_g$, define

$$
C_{gs}(Y)=
(\bar Y_{gs}-\bar Y_{g,b_g})-
(\bar Y_{0s}-\bar Y_{0,b_g}).
$$

The untreated-only lead equals $C_{gs}(Y)$. It compares changes from the reference date in the two groups. Applying the same contrast to fitted outcomes from either regression [extracts its lead coefficient](oracle-clt/ProfileInference/StaggeredLeadWeight.lean), even when other coefficients have multiple solutions. With residuals $\widehat u$ from the full regression,

$$
\widehat\ell^{\,\mathrm{full}}_{gs}
-\widehat\ell^{\,\mathrm{pre}}_{gs}
=-C_{gs}(\widehat u).
$$

The [criterion for equality](oracle-clt/ProfileInference/StaggeredLeadCriterion.lean) concerns the columns in each post-entry cell. All leads agree for every possible outcome panel if and only if

$$
\text{for every post-entry cell }(g,t)
\quad\text{there is a }v_{gt}\text{ with }X_{gt}v_{gt}=\mathbf 1.
$$

With binary treatment we have it. To use the number of stores as our only dose variable we need the same nonzero count for everybody in a given post-entry cell. We can have different counts across cells. We can also add a separate indicator to the count and satisfy the condition that way. Earlier we asked if we could get two sets of coefficients for the same fit. Now we ask if we can fit one particular vector.

To see why, write $C_{gs}(Y)=w^\top Y$ and let $P$ project onto the fitted design. [Projection symmetry](oracle-clt/ProfileInference/StaggeredLeadProjection.lean) gives $w^\top PY=(Pw)^\top Y$. Agreement for all outcomes requires $Pw=w$. The never-treated and reference rows of $w$ determine the combined unit and time effects. On a post-entry row of cohort $g$ these effects sum to $-1/N_g-1/N_0$, while the desired weight is zero. The post-entry regressors must supply a nonzero constant to cancel them. Conversely, the ability to fit constants lets us [complete every contrast](oracle-clt/ProfileInference/StaggeredLeadSpan.lean). The untreated regression needs no such cancellation.

### Can a post-entry effect produce a lead?

Yes. If a post-entry cell cannot fit a constant, we can set **every untreated outcome to zero** and obtain a positive full-regression lead for that cohort. The [construction](oracle-clt/ProfileInference/StaggeredLeadLeakage.lean) extends the contrast weights by fitting their unit and time effects on the post-entry rows. We use those extrapolated values as the only nonzero outcomes. The untreated estimate is zero. The full estimate is $w^\top w-w^\top Pw>0$.

On the Walmart design we used the 1990 cohort and compared 1988 with 1989. We scaled the constructed post-entry outcomes of that cohort to $-1$. The two estimates were 0 and 0.83562. This example uses artificial outcomes.

Our dependent variable here is observed log retail employment. For each of the 203 leads and the 21 cohort-weighted averages I compared both the estimates and their county-clustered standard errors. We use the year before entry as the reference in the table.

| Years before entry | Untreated only | Full binary | Full dose |
|---:|---:|---:|---:|
| 2 | −0.00322 (0.00216) | −0.00322 (0.00216) | −0.03310 (0.00576) |
| 11 | −0.08627 (0.01205) | −0.08627 (0.01205) | −0.12792 (0.01384) |
| 20 | −0.18906 (0.03815) | −0.18906 (0.03816) | −0.17576 (0.03861) |

The full binary fit and the fit with both indicators and counts reproduced every untreated-only coefficient within $2\times10^{-12}$. The largest difference with the dose alone was 0.07246 log points for the 1990 cohort in 1985. The residual identity held within $4\times10^{-16}$.

When we can fit the constant we get the same uncorrected county-clustered covariances both ways. To see this, take the change for one county, subtract its group mean change and multiply by the signed weight for that group. We get [each county’s contribution](oracle-clt/ProfileInference/StaggeredLeadCluster.lean) to the lead this way in either regression. Then why did we get 748.7 for the joint Wald statistic on the 203 leads in the untreated sample and 748.1 in the full binary regression? We have different numbers of observations and regressors so we get different default finite-sample corrections. We haven’t derived the null distribution.

### Can both leads vanish under selection on gains?

Yes. If I drop the observations after entry I get zero for the [mean of the untreated-only lead](oracle-clt/ProfileInference/StaggeredLeadMean.lean) iff the two groups have the same mean change between the two dates before entry. If I have the full mean model right I estimate its lead without bias either way. With all the rows I can bias the lead just by getting the model wrong after entry.

Consider [four units and four periods](oracle-clt/ProfileInference/StaggeredLeadSelection.lean). One unit is never treated. Three enter together in the third period at doses 1, 2 and 3 and keep those doses. Untreated outcomes and errors are zero. In the first post-entry period the slopes are $1,-1,1/3$. The gains are therefore $1,-2,1$. In the last period the signs reverse.

The gains sum to zero and their inner product with the doses is $1-4+3=0$. They also sum to zero across dates for each unit. Both lead estimates are zero. Yet the dose path identifies the unit and hence the slope. Knowing only the cohort leaves the three slopes possible. Limited selection fails under every probability law assigning positive mass to all four units.

[Regression checks and constructed outcomes](output/chapter13-leads.md) · [R notebook](report/chapter13-leads.Rmd) · [R calculations](code/dose_leads.R).

### Which covariance belongs to first entry?

The first Walmart opening has an estimated effect of 0.02483 log points. Its county-clustered standard error is 0.00264. We found an indexing error in the R chapter at commit `9068c14`. With `fixest` 0.14.2, `coef(es)` returns 35 event-time averages and `vcov(es)` returns the covariance of 308 cohort-period coefficients. The code uses positions from the first object in the second. For entry it takes the variance of the 1993 cohort sixteen years before entry. That gives a standard error of 0.02504.

Let $A$ average cohort-period coefficients at each event time using the cohort counts. The [covariance calculation](oracle-clt/ProfileInference/HonestAggregation.lean) applies the same weights on both sides.

$$
\widehat\beta=A\widehat b,\qquad
\widehat\Sigma=A\widehat V A^\top .
$$

We independently computed all 121 entries of the selected covariance from county contributions. The maximum discrepancy was below $3\times10^{-16}$. We also checked the displayed standard errors and the aggregation helper in `HonestDiD` 0.2.8.

| First-entry interval | Original code | Corrected covariance |
|---|---:|---:|
| Conventional 95% | [−0.02426, 0.07391] | [0.01965, 0.03001] |
| $M=0$ | [−0.12283, 0.16595] | [0.01539, 0.02787] |
| $M=0.005$ | [−0.12608, 0.16963] | [0.01117, 0.03213] |
| $M=0.010$ | [−0.13040, 0.17335] | [0.00635, 0.03692] |

For the first store I get an estimate of 0.02483 with a standard error of 0.00264. If I take 0.02504 instead I’m using the wrong estimate, the lead sixteen years before entry for the 1993 cohort. In the [R correction](output/chapter13-honest.patch) we match both covariance indices to the coefficients. Now all three sensitivity intervals exclude zero. Here we look at first entry. In the regression with trends by cohort we estimated a slope per store.

### Which leads enter the sensitivity calculation?

We give the conditional least-favorable procedure (C-LF) five leads and six estimates after entry. By default with more than one post-entry period we keep only those involving a post-entry date. We drop four involving only dates before entry. Set the last pre-entry year to zero and the first second difference we keep is

$$
x-\theta=\widehat\beta_{-2}+\widehat\beta_0-\theta .
$$

Here $\theta$ is the proposed entry effect. At the population values this difference equals the change in the untreated differential trend at entry. Bounding its magnitude by $M$ gives the sharp interval $[x-M,x+M]$ for the retained population restrictions. The five later effects are free. We can choose them to continue the violation along the line through the reference and entry dates.

Let $s$ be the standard error of $x$ and $S$ the largest standard error among the six differences. For a slack $\eta$, each absolute difference must be at most $M+\eta s_j$. The first difference is fixed and all later ones can be made zero. The [minimum slack](oracle-clt/ProfileInference/HonestProgram.lean) is

$$
\eta(\theta)=\max\left\{\frac{|x-\theta|-M}{s},-\frac{M}{S}\right\}.
$$

We get $x=0.02161$, $s=0.00320$ and $S=0.00409$ with the matched covariance. The later outcomes drop out of the center. Their uncertainty can still affect $S$.

### What coverage does the continuous test guarantee?

For size $\alpha=0.05$, the first stage uses $\kappa=0.005$. With exact calibration its cutoff $L$ satisfies $\Pr(Z>L)=\kappa/2$ for a standard normal $Z$. A selected signed entry row stays maximal above $-M/S$. The first stage caps it at $L$. The [truncated normal calculation](oracle-clt/ProfileInference/HonestTruncation.lean) chooses $c$ so that

$$
\Pr(c<Z\le L)
=\frac{\alpha-\kappa}{1-\kappa}\Pr(-M/S<Z\le L).
$$

The [inverted test](oracle-clt/ProfileInference/HonestHybrid.lean) accepts $|x-\theta|\le M+sc$. Suppose $x=\theta+u+sZ$ with $|u|\le M$ and fixed known scales. Lean proves [coverage of at least $1-\alpha$](oracle-clt/ProfileInference/HonestCoverage.lean) whenever the first-stage upper tail is at most $\kappa/2$. At $M=0$ exact calibration gives equality. The proof constructs the [Gaussian quantiles](oracle-clt/ProfileInference/HonestQuantile.lean) and uses a [density ratio bound](oracle-clt/ProfileInference/HonestTail.lean) on the two shifted tails.

For estimated scales, let $\delta$ bound the shortfall of the standardized error probability from the normal probability on any interval. For $e\ge 0$ with $\alpha+(1+\alpha)e\le 1/2$, the [finite-sample bound](oracle-clt/ProfileInference/HonestPlugIn.lean) is

$$
\Pr(\theta\ \text{accepted})\ge
1-\alpha-(1+\alpha)e-\delta-\Pr\{(1+e)\widehat s<s\}.
$$

If we overestimate the scale of the entry contrast we can be as far off as we like here. We only have to bound the probability of [underestimation of the entry contrast scale](oracle-clt/ProfileInference/HonestScale.lean). We let the estimates and the estimated scales depend on each other. We don’t have these error bounds for the counties in our example.

### What does grid inversion change?

The package simulates $L$ and returns the smallest and largest accepted points on a grid. The scalar rule reproduced all 6,000 decisions across the two covariance inputs and three values of $M$. The simulation and the grid each affect coverage. A simulated cutoff that is too low can reduce coverage. Even with an exact cutoff, [rounding the endpoints inward](oracle-clt/ProfileInference/HonestGrid.lean) reduces coverage at an interior midpoint when $M=0$.

For a Gaussian reference experiment with the matched covariance held fixed, $\theta=0$ and $M=0$, the exact continuous rule covers with probability 0.95000. Its grid version covers with probability 0.94804. Using the seed-zero simulated cutoff gives 0.95071 before rounding and 0.94878 on the grid. These are analytical probabilities under that reference law. They do not establish repeated-sample coverage for Walmart.

[Full comparison](output/chapter13-honest.md) · [R notebook](report/chapter13-honest.Rmd) · [Calculations](code/dose_honest.R) · [Chapter patch](output/chapter13-honest.patch).

## Chapter 14. Instrumental variables and regression discontinuity

### What does random assignment identify?

For Equations 1–2 we assume that both assignment arms have positive probability. Assignment $Z$ is independent of $(W(0),W(1),Y(0),Y(1))$. We observe $W=W(Z)$ and $Y=Y(W)$. The second equality imposes exclusion. We allow treatment choice and potential outcomes to depend on one another.

Write $\Delta V=E[V\mid Z=1]-E[V\mid Z=0]$. Let $C$ denote compliers and $D$ defiers. For a measurable function $f$ with integrable potential values, put $H=f(1,Y(1))-f(0,Y(0))$. We prove

$$
\Delta f(W,Y)=E[1_C H]-E[1_D H].
$$

Random assignment lets us evaluate both responses in the same population. Always-takers and never-takers contribute zero. Defiers enter with a minus sign. Under monotonicity there are no defiers. Taking $f(W,Y)=W$ gives $\Delta W=P(C)$. Taking $f(W,Y)=Y$ gives the assignment effect. When $P(C)>0$,

$$
\frac{\Delta Y}{\Delta W}=E[Y(1)-Y(0)\mid C].
$$

The denominator also equals $1-P(W=0\mid Z=1)-P(W=1\mid Z=0)$. For square-integrable $V$, the unique population regression of $V$ on a constant and $Z$ has intercept $E[V\mid Z=0]$ and slope $\Delta V$. Changing either fitted arm mean increases expected squared error by the squared change times that arm's probability. Since $\operatorname{Cov}(V,Z)=P(Z=1)P(Z=0)\Delta V$, both the slope ratio and the covariance ratio give the same complier effect. These are population results. They give no sampling guarantee for a small first stage.

[Assignment](oracle-clt/ProfileInference/BinaryIVTrial.lean) · [Response types](oracle-clt/ProfileInference/BinaryIVIdentification.lean) · [Covariances](oracle-clt/ProfileInference/BinaryIVRegression.lean) · [Least squares](oracle-clt/ProfileInference/BinaryIVProjection.lean)

### Can we tell who loses?

We identify more than the mean gain among compliers. For any Borel set $B$, the theorem `complierLaw` gives

$$
\begin{aligned}
P(Y(1)\in B\mid C)&=\frac{\Delta (W\,\mathbf{1}_{\{Y\in B\}})}{\Delta W},\\
P(Y(0)\in B\mid C)&=-\frac{\Delta ((1-W)\,\mathbf{1}_{\{Y\in B\}})}{\Delta W}.
\end{aligned}
$$

We know each distribution separately. The observed data can leave the pairing undetermined. Suppose everyone complies and $Z$ and $U$ are independent fair binary draws. Set $Y(1)=(1+U)/2$. If $Y(0)=U$, nobody loses. If $Y(0)=1-U$, half lose. Theorems `equalLaw` and `harmed` verify the identical distribution of $(Z,W,Y)$ and the two harm probabilities. The average gain is $1/4$ in both populations.

[Observed distributions](oracle-clt/ProfileInference/BinaryIVLaw.lean) · [Two pairings](oracle-clt/ProfileInference/BinaryIVPairing.lean)

### How wide is the ATE interval?

Now assume $0\leq Y(d)\leq 1$ almost surely for each treatment. Define

$$
L=E[WY\mid Z=1]-E[(1-W)Y+W\mid Z=0].
$$

Under random assignment, exclusion and monotonicity, the sharp set for the population average effect is

$$
[L,\ L+1-\Delta W].
$$

Its width is the share of always-takers and never-takers. To reach the lower endpoint, give never-takers a treated outcome of zero and always-takers a control outcome of one. To increase the effect by $t(1-\Delta W)$, replace these two values by $t$ and $1-t$ for $0\leq t\leq1$. Only missing outcomes change. The construction preserves independence and leaves each observed triple unchanged almost surely. The theorem `sharp` also covers zero compliers, when the Wald ratio is undefined.

We [enumerated 162 populations](output/chapter14-binary.md) with three assignment probabilities, three complier shares, two pairings and nine choices of $t$. With half complying, the same observed distribution gave a complier effect of $0.25$ and allowed population effects from $-0.125$ to $0.375$. These populations illustrate the identification argument. The Gaussian example in the chapter uses continuous treatment and a continuous instrument.

[Bounds](oracle-clt/ProfileInference/BinaryIVBounds.lean) · [Attainment](oracle-clt/ProfileInference/BinaryIVCompletion.lean) · [Sharp set](oracle-clt/ProfileInference/BinaryIVLaw.lean) · [R notebook](report/chapter14-binary.Rmd)

### What selects the control coefficient?

Equation 3 defines $V=W-E[W\mid Z]$ and writes $\varepsilon=\rho V+\eta$. The conditional mean gives $E[ZV]=0$. If the instrument is valid, then for every $r$,

$$
E[Z(\varepsilon-rV)]=E[Z\varepsilon]-rE[ZV]=0.
$$

The two instrument moments alone leave $\rho$ undetermined. With an intercept and $\operatorname{Var}(V)>0$, the projection condition $\operatorname{Cov}(V,\eta)=0$ selects

$$
\rho=\frac{\operatorname{Cov}(V,\varepsilon)}{\operatorname{Var}(V)}.
$$

In the Gaussian example $V=W-0.64Z$ and $\varepsilon=M+U$. We get $\operatorname{Var}(V)=0.5904$, $\operatorname{Cov}(V,\varepsilon)=0.36$ and $\rho=25/41$. Joint normality makes the remaining error independent of $Z$ and $V$. Without that distributional assumption, orthogonality alone establishes a projection.

[Population moments](oracle-clt/ProfileInference/ControlIVPopulation.lean) · [R replication](output/chapter14-control.md)

### Why do the two fitted slopes agree?

Center the variables and let $H=\hat\pi Z$ and $\hat V=W-H$. The first-stage projection gives $H^\top\hat V=0$. Regressing $Y$ on $W$ and $\hat V$ uses the same columns as regressing $Y$ on $H$ and $\hat V$. The latter slopes are $\hat\beta$ and $\hat\beta+\hat\rho$. When both columns vary,

$$
\hat\beta=\frac{H^\top Y}{H^\top H}=\frac{Z^\top Y}{Z^\top W},
\qquad
\hat\rho=\frac{\hat V^\top Y}{\hat V^\top\hat V}-\hat\beta.
$$

In the [earlier proof](CausalEconometricsLean/InstrumentCutoff.lean) of Equation 4 for a finite sample we used the normal equations. This time we start with the columns of data including the column of ones. We derive both projections and write them in terms of sample covariances.

Under independent and identically distributed sampling with finite second moments, both coefficients converge almost surely to the corresponding population ratios. We require a nonconstant instrument, nonzero instrument–treatment covariance and positive residual variance. Instrument validity gives the structural treatment slope. The first-stage residual at each fixed observation converges to the residual from the population linear projection. For that residual to equal $W-E[W\mid Z]$, the conditional mean must be affine in $Z$.

[First stage](oracle-clt/ProfileInference/ControlIVFirst.lean) · [Projections](oracle-clt/ProfileInference/ControlIVFit.lean) · [Moment ratios](oracle-clt/ProfileInference/ControlIVMoments.lean) · [Sample columns](oracle-clt/ProfileInference/ControlIVRows.lean) · [Consistency](oracle-clt/ProfileInference/ControlIVSampling.lean) · [Residual limit](oracle-clt/ProfileInference/ControlIVResidual.lean)

### Why do the standard errors differ?

Let $e$ be the augmented regression residual. The structural residual for 2SLS is $e+\hat\rho\hat V$. The manual second stage uses $e+(\hat\beta+\hat\rho)\hat V$. Since $e$ is orthogonal to $\hat V$,

$$
\|e+c\hat V\|^2=\|e\|^2+c^2\|\hat V\|^2.
$$

All three slope variance estimates divide the residual mean square by $H^\top H$. We reran the chapter's 10,000 observations. All three fits gave $0.97241653$. The standard errors were $0.02313$ for 2SLS, $0.02954$ for manual second-stage OLS and $0.02173$ for augmented OLS.

The relative difference persists in large samples. Under the book's covariance values the structural residual mean square converges to $2$ and the augmented one to $73/41$. The augmented variance estimate divided by the 2SLS estimate converges almost surely to $73/82$. This is a ratio of estimated variances. The corresponding standard error ratio tends to $\sqrt{73/82}$.

[Residual sums](oracle-clt/ProfileInference/ControlIVVariance.lean) · [Variance limits](oracle-clt/ProfileInference/ControlIVLimit.lean)

### When is the residual test exact?

Suppose the true centered first-stage disturbance is $W-\pi Z$. Its difference from $\hat V$ is $(1-\pi/\hat\pi)H$. Conditional on the observed design, the treatment coefficient in the mean response shifts by $\rho(1-\pi/\hat\pi)$. That shift vanishes under $H_0:\rho=0$.

For a full-rank design and independent Gaussian errors with common positive variance conditional on the design, Lean proves the exact null law

$$
\frac{\hat\rho}
{\hat\sigma\sqrt{1/\|\hat V\|^2+1/\|H\|^2}}
\ \sim\ t_{n-3},
\qquad \hat\sigma^2=\frac{\|e\|^2}{n-3}.
$$

Here $n>3$. We obtained $\hat\rho=0.63658$ and $t=22.827$ in the book example. The test rejects zero. Interpreting this as evidence of endogeneity requires a valid instrument.

We checked the 5% Durbin–Wu–Hausman test in 4,000 samples of 10,000 observations. We drew independent standard normals $Z,V_*,U$ and set $W=0.64Z+\sqrt{0.5904}V_*$. With $Y=W+U$ the ordinary test rejected in 4.8% of samples. With $Y=W+ZV_*U$ the conditional mean was unchanged, but the error variance depended on the regressors. The ordinary test rejected in 26.0% of samples and the HC0 version in 4.7%. The HC0 result is a simulation check. The exact Student theorem assumes constant conditional variance and Gaussian errors.

[Coefficient weights](oracle-clt/ProfileInference/ControlIVWeights.lean) · [Student law](oracle-clt/ProfileInference/ControlIVTest.lean) · [R notebook](report/chapter14-control.Rmd) · [Simulation code](code/iv_control.R)

### When do covariates preserve a complier interpretation?

For Equations 5–7, let $U$ be the closed linear span of the controls, including a constant. Write $q$ for the projection of $Z$ onto $U$. The first stage projects $W$ onto $U$ and $Z$. If $E[(Z-q)W]\ne0$, fitted treatment and the controls span the same space as the instrument and controls. The second-stage normal equations therefore give a unique slope

$$
\beta(q)=\frac{E[(Z-q)Y]}{E[(Z-q)W]}.
$$

We prove this argument in a real inner product space and specialize it to square-integrable random variables. Redundant controls do not change the slope.

Assume binary assignment and treatment, exclusion, monotone uptake and a positive complier share. Given $X$ and both potential treatments and outcomes, the assignment probability is $p(X)$ with $0<p(X)<1$. Put $v=p(1-p)$. If $p$ belongs to the control space then $q=p$ almost surely. The slope becomes

$$
\beta(p)=\frac{E[v\tau_C(X)\mid C]}{E[v\mid C]},
\quad
\tau_C(X)=E[Y(1)-Y(0)\mid X,C].
$$

We take the conditional expectation under the distribution of compliers. This permits continuous covariates. The gap from the average complier effect is the covariance of $v$ and $\tau_C$ among compliers divided by their mean $v$. The [finite-group calculation](CausalEconometricsLean/InstrumentCutoff.lean) is `richPlivGap`.

[Assignment](oracle-clt/ProfileInference/RichIVAssignment.lean) · [Two stages](oracle-clt/ProfileInference/RichIVProjection.lean) · [Control space](oracle-clt/ProfileInference/RichIVControls.lean) · [Score moments](oracle-clt/ProfileInference/RichIVScore.lean) · [Conditional effects](oracle-clt/ProfileInference/RichIVCompliers.lean)

### How large can the error be under zero effects?

[Model.uniform](oracle-clt/ProfileInference/RichIVValidity.lean) gives the qualification in Equation 7. Fix assignment and uptake with a nonzero projected first stage. The slope respects the bounds on complier gains for every admissible outcome if and only if $q=p$ almost surely. For a single outcome, take $Y=W$. The numerator equals the denominator, so the slope is one even when the projection is wrong.

To see what goes wrong, write $A$ for always-takers and $G=Y(1)-Y(0)$. The numerator is

$$
E[(p-q)Y(0)]+E[\{(p-q)1_A+p(1-q)1_C\}G].
$$

The denominator is the mean of the expression in braces. With a positive first stage, always-takers receive negative weight where $q>p$. A common baseline can also change the slope. If $Y(0)=Y(1)=b(X)$ with $0\le b\le1$, Lean proves the sharp bound

$$
\max_b|\beta(q)|=\frac{E|p-q|}{2|E[(Z-q)W]|}.
$$

The intercept implies $E[p-q]=0$. Setting $b=1\{p>q\}$ attains the bound. In the chapter's assignment and treatment design, replacing the outcome by this zero-effect example yields $1.24156$ with linear controls and $0.37974$ with a degree-seven polynomial.

RESET can miss such a violation. Give $X=-2,-1,0,1,2$ equal probability and set the five propensities to $(9,4,14,4,9)/16$. The residual from $q=1/2$ is orthogonal to powers zero through three. Adding $X^2$ and $X^3$ gives no population improvement. With full compliance and the baseline above, the slope is $0.4$ despite zero effects.

[Response types and RESET](oracle-clt/ProfileInference/RichIVTypes.lean) · [Sharp bound](oracle-clt/ProfileInference/RichIVSharp.lean) · [Necessity](oracle-clt/ProfileInference/RichIVNecessity.lean) · [Equivalence](oracle-clt/ProfileInference/RichIVValidity.lean)

### What do the fitted forests change?

The earlier finite-profile result `projectedIVGap` expresses the slope change from using a polynomial projection in terms of its propensity error. We reran the [8,000 observations](output/chapter14-rich.md) and reproduced every held-out prediction. The sample complier mean was $0.61490$ and the population complier effect was $0.60410$.

| Estimator | Sample | Population comparison |
|---|---:|---:|
| Unadjusted Wald | 1.83879 | 1.89229 |
| Linear 2SLS | 0.48632 | 0.55507 |
| Degree-seven 2SLS | 0.49657 | 0.57664 |
| Forest PLIV | 0.51005 | 0.58046 |

The last comparison uses the true conditional means. For fitted instrument and outcome means $m$ and $l$, the PLIV numerator differs from the ideal one by $E[(p-m)(E[Y\mid X]-l)]$. Replacing $Y$ and its fit by treatment and its fit gives the denominator correction. We integrated both corrections over fresh observations, holding each fold's fits fixed. The pooled ratio was $0.57655$. This calculation separates the effect of those fits from variation in the held-out observations.

The book fixes 500 trees at depth five. Each univariate forest has at most 15,500 splits. Its predictions take at most 15,501 distinct values. The true propensity increases strictly on $[0,1/5]$. Lean proves that no sequence of such forests converges in measure to this curve under the uniform covariate distribution. Thus we cannot justify convergence to $0.58046$ by claiming that these propensity fits become consistent. The product corrections might still cancel.

[Score errors](oracle-clt/ProfileInference/RichIVDrift.lean) · [Split count](oracle-clt/ProfileInference/RichIVTrees.lean) · [Fixed forest limit](oracle-clt/ProfileInference/RichIVForest.lean)

### When does inverse weighting recover LATE?

Equation 8 uses $Z/p-(1-Z)/(1-p)$. With the true propensity, the denominator is the complier share. The numerator is the complier share times the average complier effect. For this identification argument we assume square-integrable outcomes and reciprocal propensities.

[Prediction](oracle-clt/ProfileInference/RichIVSampling.lean) puts the error condition on the fitted propensity. With independent, identically distributed draws and a fixed $c>0$, we require both the true and fitted probabilities to lie in $[c,1-c]$ and

$$
\left(\frac1n\sum_{i=1}^n(\hat p_{ni}-p(X_i))^2\right)^{1/2}\longrightarrow 0
\quad\text{almost surely}.
$$

Can we use the same people for both fits and estimation? Yes. Under our assignment, outcome and complier assumptions we get the two limits in [RichIV.consistent](oracle-clt/ProfileInference/RichIVConsistency.lean). Eventually the denominator is positive and we get almost sure convergence of the ratio to LATE. Clipping keeps the inverse weights bounded. We still need the error above to go to zero.

The chapter gives the formula. We added a comparison using the same data. The estimate was $0.50912$ with known probabilities and $0.66084$ using a logit with the true linear and sine terms. With the forest predictions clipped to $[0.01,0.99]$, it was $0.10327$. Moving the lower bound from $0.005$ to $0.05$ and adjusting the upper bound symmetrically moved the estimate from $-0.00878$ to $0.67665$. These are sensitivity calculations. The consistency theorem does not certify the fixed forest.

[Error bound](oracle-clt/ProfileInference/RichIVFitted.lean) · [Sampling](oracle-clt/ProfileInference/RichIVSampling.lean) · [Consistency](oracle-clt/ProfileInference/RichIVConsistency.lean) · [Notebook](report/chapter14-rich.Rmd) · [R code](code/iv_rich.R)

### What does the observed law tell us at the cutoff?

[One-sided averages](oracle-clt/ProfileInference/CutoffSupport.lean)

A conditional mean can change at an isolated score of probability zero without changing the data distribution. For Equations 9–11 we start with the joint law of score $X$, outcome $Y$ and uptake $W$. We require positive probability in every open interval immediately to either side of $c$. For a response $R$, define

$$
D_h(R)=E[R\mid c<X<c+h]-E[R\mid c-h<X<c].
$$

We assume an integrable conditional mean on each side with a continuous extension to $c$. Theorem `Side.limit` recovers each extension at $c$ by averaging over its side as $h$ decreases to zero. Theorem `sideUnique` shows that any two such extensions from the same side agree at $c$. A mass at the cutoff itself enters neither average.

For sharp assignment, `sharp` gives the limiting difference of the two potential-outcome means under the corresponding conditional mean identities. For fuzzy assignment, suppose the outcome and treatment means on the left extend as $y,w$. On the right they extend as $y+p\tau,w+p$, where $p$ is the complier share and $\tau$ the complier mean gain under exclusion and monotonicity. Theorem `fuzzy` gives $D_h(Y)/D_h(W)\to\tau(c)$ when $p(c)\ne0$. In the mortgage data no score lies within half a quarter of the cutoff. Theorem `noSupport` shows why these averages cannot recover the limits there.

### Which scores enter the corrected interval?

[Local fits](oracle-clt/ProfileInference/CutoffFit.lean) · [Rank](oracle-clt/ProfileInference/CutoffRank.lean) · [Bias](oracle-clt/ProfileInference/CutoffCorrection.lean) · [R calculations](output/chapter14-rd.md) · [Notebook](report/chapter14-rd.Rmd) · [Code](code/rd_local.R)

For Equations 9–10, we condition on the scores and fix both bandwidths. On one side let $x_i$ be distance from the cutoff with its sign. Fit a line with triangular weights at bandwidth $h$ and a quadratic at bandwidth $b$. Two distinct scores with positive weight suffice for the line. Three suffice for the quadratic. Theorems `minimizes` and `coefficient` derive the weighted least squares fits and express each coefficient as a weighted sum of the outcomes.

Write $a$ for the intercept weights of the line and $q$ for the weights on the quadratic coefficient of the second fit. The corrected intercept uses weights

$$
r_i=a_i-\kappa q_i,\qquad \kappa=\sum_j a_j x_j^2.
$$

For a mean $u+vx+wx^2$, the expected intercept of the line is $u+\kappa w$. The pilot estimates $w$. Theorem `exactQuadratic` shows that the corrected weights recover $u$. If the mean differs from the quadratic by at most $M|x|^3$, then `residualBias` bounds the remaining absolute bias by $M\sum_i|r_i||x_i|^3$. For the jump we subtract the left intercept from the right and add the two bias bounds.

We reran the R chapter at `9068c14` with `rdrobust` 4.0.0. We reconstructed each fit at the selected bandwidths and checked the estimates, standard errors and intervals against both the package and the chapter cache. The reported local sample sizes describe the line. The wider pilot gives nonzero corrected weights to 89 additional students and 219 additional races.

| Example | Line | Pilot | Original jump | Corrected jump | Robust 95% interval |
|---|---:|---:|---:|---:|---:|
| GPA | 192 | 281 | 2.030 | 2.041 | [1.334, 2.748] |
| Senate | 683 | 902 | 7.414 | 7.507 | [4.094, 10.919] |

### How does the correction change precision?

[Sampling moments](oracle-clt/ProfileInference/CutoffSampling.lean) · [Neighbor differences](oracle-clt/ProfileInference/CutoffNeighbors.lean) · [Gaussian law](oracle-clt/ProfileInference/CutoffGaussian.lean) · [Variance bound](oracle-clt/ProfileInference/CutoffPrecision.lean) · [Coverage](oracle-clt/ProfileInference/CutoffInterval.lean)

Let $r$ now include the signs for the jump. Under pairwise independent responses with finite second moments, `samplingVariance` gives $s^2=\sum_i r_i^2 v_i$, where $v_i$ is the variance of response $i$. Theorem `varianceCorrection` includes the covariance of the two fits. They reuse observations.

Let $J_i$ count the neighbors of $i$, excluding $i$ itself. We compare $Y_i$ with their mean $\bar Y_i$. For fixed nonempty neighbor sets the estimate is

$$
\widehat V=\sum_i r_i^2 U_i,\qquad
U_i=\frac{J_i}{J_i+1}(Y_i-\bar Y_i)^2.
$$

With common variance, `nnBias` gives $E[\widehat V]=s^2+\sum_i r_i^2 J_i(m_i-\bar m_i)^2/(J_i+1)$, where $m_i$ is the response mean. Differences in means within the neighborhood raise the expectation. Theorem `nnExpectation` also allows unequal variances.

For independent Gaussian errors, `pivot` gives the exact normal law after centering at the expected jump and dividing by $s>0$. Suppose the absolute bias is at most $B$. For common variance, assume each $U_i$ has a finite second moment and $\sum_j|\operatorname{Cov}(U_i,U_j)|\le L$ for every $i$. For $0<d<s$ and $z\ge0$, `nnCoverage` gives

$$
\begin{aligned}
P\bigl(|\widehat\tau-\tau|\le z\sqrt{\widehat V}+B\bigr)
&\ge P(|Z|\le zd/s)\\
&\quad-\frac{L\sum_i r_i^4}{(s^2-d^2)^2},\qquad Z\sim N(0,1).
\end{aligned}
$$

The penalty bounds the chance that the estimated variance falls below $d^2$. The proof allows overlapping neighbor sets and dependence between the jump and its standard error. The bound can be uninformative if a few observations carry large weights.

We checked how often the corrected interval covers the true GPA jump. We fixed the 1,000 GPA scores $X$ and drew 2,000 new samples from $Y=10+1.5X+2\,1\{X>3\}+\varepsilon$, with independent standard normal errors. We held the chapter bandwidths fixed for the first three rows. In the last row we let the package select both bandwidths again for every draw.

| Scale used at the corrected center | Mean SE | Coverage | Monte Carlo SE |
|---|---:|---:|---:|
| Known | 0.384 | 94.65% | 0.50 pp |
| Estimated for the original line | 0.308 | 87.05% | 0.75 pp |
| Estimated for the corrected fit | 0.381 | 94.00% | 0.53 pp |
| Corrected with bandwidths reselected | 0.407 | 93.10% | 0.57 pp |

We fixed the corrected fit and calculated what the variance estimate should average out to. We got 0.14780. I get 0.14737 in the simulation. Here we have proved exact 95% coverage only when we know the scale. We haven’t settled what happens if we choose the bandwidths using the same outcomes.

### What happens when the first stage changes sign?

[Ratio and test](oracle-clt/ProfileInference/CutoffFuzzy.lean) · [Quarter effects](oracle-clt/ProfileInference/CutoffQuarter.lean)

For Equation 11 the mortgage example adjusts home ownership and veteran status for race and birthplace. We recover the common covariate slopes from the residuals of the two local lines. The conventional jumps are $y=-0.024242$ and $w=-0.010235$. Their ratio is 2.368. The joint fit uses $h=2.612$ and $b=5.371$ quarters. The corrected jumps are $-0.023016$ and $+0.008187$. The separate first-stage regression in the chapter sets $b=h$ and gives a corrected jump of $-0.002475$. The two regressions agree on the conventional first stage.

Why does the package report 6.512 when the ratio of the two corrected jumps is $-2.811$? Write $d_y,d_w$ for the changes in the jumps. The package linearizes the ratio. Theorem `ratioGap` gives the exact discrepancy when both denominators are nonzero.

$$
\begin{aligned}
T&=\frac yw+\frac{d_y-(y/w)d_w}{w},\\
T-\frac{y+d_y}{w+d_w}
&=\frac{d_w(d_y-(y/w)d_w)}{w(w+d_w)}.
\end{aligned}
$$

The change in the denominator exceeds its original magnitude. Neither ratio gives a useful estimate here. We can test a proposed effect $t$ without dividing by the treatment jump. For the joint covariance estimate $V$, we retain $t$ when

$$
(y-tw)^2\le z^2(V_{yy}-2tV_{yw}+t^2 V_{ww}).
$$

Subtracting the right side gives $At^2-2Bt+C$. Theorem `allEffects` proves that $A<0$ and $AC-B^2\ge0$ suffice to retain every real effect. At the 95% normal critical value, both the conventional and corrected pairs satisfy these conditions. Every probability effect in $[-1,1]$ passes. Theorem `nullCoverage` gives exact acceptance probability for a centered Gaussian null contrast with known positive scale. Here we use estimated covariances with binary responses and selected bandwidths. The inversion is a diagnostic.

The local window contains three quarters on each side. Why do calendar-quarter indicators destroy identification? Write $q$ for calendar quarter and $x$ for the centered score. On the nearest four quarters on each side,

$$
1\{x>0\}=(x+2.5)/4-g(q),\qquad
(g(1),g(2),g(3),g(4))=(0,1/4,1/2,-1/4).
$$

We can change the jump and offset it with the line and quarter effects at every observed score. Theorem `Mortgage.threshold` proves that the jump in this model with separate lines and common quarter effects is identified exactly when the symmetric window contains at least five consecutive scores per side. At five, a repeated quarter pins down each slope and a shared quarter pins down the jump. This is a rank result for the specified regression. The support gap at zero remains.

### Cutoff designs

[Lean source](CausalEconometricsLean/InstrumentCutoff.lean). For equations 9–10, sharpLimits proves that the two one-sided limits of the observed mean equal the treated and untreated potential-outcome means at the cutoff under sharp assignment and continuity. For equation 11, fuzzyLocalWald proves the shrinking-window Wald limit starting from the exclusion and monotonicity decomposition. Continuous baseline means, complier share and complier gain, together with a positive first-stage jump, give the cutoff complier effect. For the mortgage application, discreteCutoffGap constructs two continuous regression functions that agree at every supported quarter of birth and differ at the cutoff. A perturbation confined to the gap changes the extrapolated value while preserving every observed conditional mean. I get 0.17017 with robust standard error 0.04593 for the 12-quarter 2SLS regression in the book. We have 56,901 observations. How close can we get to the cutoff with so many observations? We have only 24 different scores. The closest on either side is half a quarter from zero. Our estimate depends on how we extrapolate. For the adjacent-quarter analysis, adjacentWaldDrift splits the observed Wald ratio into the causal jump ratio and a term from the background trends in uptake and outcome. Theorem adjacentStageInterval converts a bound on the uptake trend into bounds on the true first-stage jump. R reproduced 2,285 observations to the left and 2,214 to the right. The veteran share fell from 0.48009 to 0.41734. The home-ownership contrast was −0.035 (permutation p = 0.011), and the ratio was 0.550. If the underlying uptake trend across these two scores were −0.054 per quarter, the implied first-stage jump would be approximately −0.009. This is a sensitivity calculation conditional on that slope.

For the monotonicity assumption, `defierShareRange` gives the sharp range of defier shares compatible with two conditional treatment uptake probabilities. Given uptake p₀ under assignment zero and p₁ under assignment one, any defier share from max(0, p₀ − p₁) through min(p₀, 1 − p₁) is feasible. In the simulation at X = 0, uptake rises from 0.1680 to 0.6013. Those probabilities alone permit defier shares from zero to 0.1680. Integrating the conditional upper bound over the simulated covariate distribution gives 0.16094. The data generator selects zero defiers by using the same uniform draw for both potential treatment states. A positive first stage alone cannot establish that choice.

Theorem `twoInstrumentContrastUnique` checks the rank condition for the 12-quarter veteran-status regression. The two instrument equations distinguish the treatment coefficient and its interaction with the running variable when their coefficient matrix has nonzero determinant. On the 56,901 fitted observations we residualized both instruments and both endogenous variables against birthplace, calendar quarter of birth, the running variable and the race control. The two sample canonical correlations are 0.27042 and 0.08365. Their squares, 7.31% and 0.70%, describe the two independent directions of linear association after adjustment. Both directions are present in the sample, with less information in the second. Theorem `cutoffARResidualMoment` verifies the moment identity used to test proposed values of both coefficients without inverting the first stage. For the joint null that both coefficients are zero, we regressed home ownership directly on the exogenous controls and both excluded instruments. Their joint heteroskedasticity-robust Wald statistic was 14.5189 (two-degree-of-freedom asymptotic p = 0.0007035). This Anderson–Rubin test rejects the joint null under the IV assumptions and the chapter’s sampling model. It leaves open which coefficient differs from zero.

How much could defiers change the Wald interpretation? Under instrument exogeneity and exclusion, let the net first stage be $s>0$, the defier share be $d$, and the two stratum-average treatment effects be $t_C$ and $t_D$. Theorem `defierWaldSensitivity` gives the signed difference between the Wald ratio and the complier effect as $d(t_C-t_D)/s$. If the two effects differ by at most $G$, the uptake probabilities at $X=0$ above give an absolute discrepancy of at most $0.1680G/(0.6013-0.1680)$, about $0.388G$. This calculation uses a conditional Wald ratio and a stated bound on effect heterogeneity.

What if assignment also affects the outcome directly? Under exogenous assignment and monotonic uptake, `directAssignmentWald` compares the Wald ratio with the complier treatment effect holding assignment at zero. The difference equals the average direct assignment effect, evaluated at each person’s treatment under assignment one, divided by the first stage. In the simulation at $X=0$, a bound of 0.01 outcome units on that average allows a discrepancy of about 0.0231 outcome units. This bound is an illustrative sensitivity assumption.

### What does a zero permutation count mean?

[Assignment counts](oracle-clt/ProfileInference/LotteryCount.lean) · [Binary outcomes](oracle-clt/ProfileInference/LotteryBinary.lean) · [Shuffling labels](oracle-clt/ProfileInference/LotteryShuffle.lean) · [R results](output/chapter14-lottery.md) · [Notebook](report/chapter14-lottery.Rmd) · [Code](code/rd_lottery.R)

After Equation 11, the book compares the two quarters closest to the eligibility cutoff. We reran `rdd8` at commit `9068c14` and checked its results against the chapter cache. The window contains $N=4{,}499$ men, with $n=2{,}214$ on the right. Suppose every right group of size $n$ has the same probability conditional on the fixed responses under the sharp null. Theorem `shuffle` proves that shuffling the labels uniformly gives this distribution.

For a binary response let $K$ count all ones and $k$ count those on the right. Theorems `contrast` and `hypergeometric` give the difference of means and its exact two-sided probability. We include ties.

$$
\begin{aligned}
D(k)&=\frac{Nk-nK}{n(N-n)},\\
p(k)&=\frac{1}{\binom{N}{n}}\sum_{j:\,|Nj-nK|\ge |Nk-nK|}
\binom{K}{j}\binom{N-K}{n-j}.
\end{aligned}
$$

We can count the assignments with integer arithmetic. For each $j$ we choose $j$ of the ones and $n-j$ of the zeros for the right group. The observed assignment itself always enters the sum.

| Response | Ones on left | Ones on right | Difference | Exact p |
|---|---:|---:|---:|---:|
| Veteran | 1,097 | 924 | −0.06274 | 0.00002373 |
| Homeowner | 694 | 596 | −0.03452 | 0.01111432 |

[Monte Carlo ranks](oracle-clt/ProfileInference/LotteryMonteCarlo.lean) · [Zero counts](oracle-clt/ProfileInference/LotteryZero.lean)

The book draws 999 shuffles. We reproduced zero extreme draws for veteran status and eleven for ownership. Theorem `misses` gives the conditional chance of zero hits in $B$ independent shuffles as $(1-p)^B$. At the observed veteran count that chance is 97.66%.

The package `rdlocrand` 3.0 reports $r/B$ for $r$ hits. Counting the observed assignment gives $(r+1)/(B+1)$, or 0.001 and 0.012 here. Theorem `valid` proves that the rejection probability using this rank is at most the nominal level when the observed and simulated assignments are exchangeable. Repeated assignments and tied statistics are allowed. For 999 draws, `bookGrid` shows that both conventions reject at 5% exactly when $r\le49$. Averaging over all possible observed counts and the binomial distribution of hits gives rejection probabilities of 4.83% and 4.81% under the two sharp nulls with the observed margins.

### Which null does the IV test use?

[Sharp null](oracle-clt/ProfileInference/LotterySharp.lean) · [IV variance](oracle-clt/ProfileInference/LotterySandwich.lean)

With assignment $a$, write $W_i(a)$ for veteran status and $Y_i(a)$ for ownership. Suppose there is a fixed vector $u$ such that

$$
Y_i(a)=u_i+tW_i(a)\qquad\text{for every }i,a.
$$

For this proposed $t$ we can hold the adjusted outcomes $Y_i-tW_i$ fixed and permute the side labels. Theorems `sharpSize` and `sharpMC` bound the rejection probability under uniform assignment and the corresponding exchangeable simulation law. This argument needs no first-stage lower bound. A null about the average complier effect alone does not imply the displayed restriction.

The ratio 0.55024 sets the adjusted difference to zero. The book calls the large-sample TSLS test for this coefficient. Theorem `sandwich` reduces its variance calculation to the two sums of squared IV residuals divided by the squared group sizes, then divided by the squared first stage. Applying the HC1 factor $N/(N-2)$ gives SE 0.24245 and a normal p-value of 0.02324. The exact permutation p-value of 0.01111 above concerns the sharp null for ownership.

### Can balanced counts establish local randomization?

[Count law and counterexample](oracle-clt/ProfileInference/LotteryBalance.lean)

Under independent fair side labels, `binomial` gives the exact probability of an absolute count imbalance at least as large as observed. The first two distinct windows have p-values 0.297 and 0.245. Ten reported radii give only five distinct samples. We also reproduced the robust density p-value of 0.607. Its reference law on this discrete support remains open.

Consider eight people. Select four uniformly to have a latent trait. It determines their side of the cutoff and both potential outcomes. A person with the trait is on the right and has outcome one under either label. All others have outcome zero under either label. Every individual effect is zero. Theorem `selected` gives a count p-value of one. The response permutation p-value is $2/\binom{8}{4}=1/35$ in every realization. Conditional on the outcomes, only one assignment is possible. The test assumes all 70.

### How sensitive are the adjacent-quarter tests to selection?

[Conditional law](oracle-clt/ProfileInference/LotteryLaw.lean) · [Subset averages](oracle-clt/ProfileInference/LotteryExtension.lean) · [Assignment weights](oracle-clt/ProfileInference/LotteryWeight.lean) · [Tail comparison](oracle-clt/ProfileInference/LotterySensitivity.lean) · [Sharp bound](oracle-clt/ProfileInference/LotteryOdds.lean)

As a sensitivity check, suppose the side labels are independent with possibly different probabilities before we condition on $n$. Let $\Gamma\ge1$ bound the ratio of any two people's odds of being on the right. After conditioning, the probability of a right group is proportional to the product of its members' odds.

Theorems `lowerBoundedOdds` and `attains` give the largest possible probability of $k$ or fewer successes on the right. Give each failure $\Gamma$ times the odds of each success. This weights count $j$ by

$$
\binom{K}{j}\binom{N-K}{n-j}\Gamma^{n-j}.
$$

We sum through $k$ and divide by the sum over all feasible counts. The proof counts every way to extend a subset by one person. That bounds the change in average assignment weight from one success count to the next. A comparison of lower and upper sums then gives the bound.

We allocate 2.5% to each tail to allow either direction. For these negative differences we report the worst lower tail. This uses a different rejection rule from the absolute differences above.

| Response | Equal odds | Odds ratio 1.05 | Odds ratio at 2.5% |
|---|---:|---:|---:|
| Veteran | 0.0000133 | 0.000352 | 1.144 |
| Homeowner | 0.00574 | 0.03688 | 1.038 |

A 5% difference in odds can therefore move the ownership test past the threshold while leaving the veteran test below it. We computed the bounds separately for each response. They do not estimate the extent of selection or remove the underlying quarter trend.

## Chapter 15. Shift-share IV

[Lean source](CausalEconometricsLean/ShiftShare.lean). In equations 3 and 6 suppose one industry has a first stage of exactly zero. Can we leave it out of the calculation? In shockMoment we write the regional moment as a sum over industries. When all the individual denominators and the overall first stage differ from zero we get a weighted sum of IV estimates in rotemberg. Otherwise we can still multiply the reduced-form moment for our industry by its shock and divide by the overall first stage provided the latter is nonzero. This can give us a nonzero contribution even though we can’t calculate the industry IV ratio. See reducedFormContributions. So far we have just rearranged the sums. We still need an argument for exogeneity and for inference using the shocks.

Theorem `signedSlopeRange` quantifies what negative Rotemberg weights permit. Hold the weights fixed and suppose each industry slope lies between $L$ and $U$. If the negative weights have total absolute mass $m$, the aggregate slope can extend beyond either endpoint by at most $m(U-L)$. Both endpoints are attainable when the component slopes can vary freely within these bounds. Among the 20 industries in the chapter’s saved simulation, three weights were negative, with combined magnitude 0.002895. Thus the maximum excursion was 0.290% of the component range. With modified shares, five weights were negative, giving a bound of 0.716% of the range. These bounds quantify extrapolation in the decomposition. Instrument validity requires separate assumptions.

In the modified-share simulation, let $d$ be the change in industry 1’s share after applying the floor but before rescaling the row. Theorem `renormalizedShareChange` shows that the regional instrument changes by $d(g_1-B)/(1+d)$, where $B$ is its original value. Dropping industry 1 afterward leaves the original contribution of all other industries divided by $1+d$. The regional confounder therefore still enters that denominator. Both identities held to within $1.2\times10^{-15}$ across the 500 supplied rows.

Keep the exposures and the structural errors for our 500 regions. Draw new independent shocks for the industries with variance one. What variance should we get for the average score at the true slope? For each industry multiply the errors by the exposures and add over regions. Square this total and multiply by the shock variance. We combine these contributions in shockScoreVariance. I get 0.00026419. Drawing 50,000 new sets of 20 shocks I get 0.00026537. For the slope we also need the first stage.

The revised inference section explains that regional clustering omits cross-region covariance and can understate uncertainty. Theorem `regionalDiagonalGap` gives the omitted terms for the score variance under independent shocks. Each shock contributes its variance times the sum of products of distinct regions’ loadings. Those products can have either sign. For example, assign regions 1 and 3 entirely to one industry and regions 2 and 4 to another. Center the shares and give each shock unit variance. With fixed residuals (1, −1, 1, −1), the variance of the summed score is 8. With residuals (1, 1, −1, −1), it is zero. Treating regions as independent gives 2 in both cases. These numbers concern the score evaluated at the true slope.

In the modified-shares simulation, dropping industry 1 changes the IV estimate from 0.79813 to 0.47954 while holding treatment, outcome and the remaining shares fixed. Theorem `omittedIndustryWeight` explains the change. Multiply the difference between the industry-specific IV estimate (3.38489) and the full estimate by the industry weight (0.10966) divided by one minus that weight. This gives 0.31859, the full estimate minus the estimate after deletion. Weight alone therefore gives an incomplete measure of sensitivity. Theorem `omittedIndustryGap` expresses the same change in reduced-form and first-stage moments and applies even when the industry-specific slope is undefined, provided both aggregate first stages are nonzero.

Do the industry weights depend on the choice of zero for the shocks? When regional shares sum to one, subtracting a common constant from all shocks subtracts that constant from the regional instrument. The intercept absorbs this shift. Theorem `commonShockShift` verifies that the centered IV ratio stays fixed and gives the exact change in each industry weight. Using the chapter’s modified shares and subtracting the mean shock changed industry 1’s weight from 10.97% to 8.85%. The IV estimate was 0.79813 under both choices.

### Which regression belongs at the shock level?

[Regional fit](oracle-clt/ProfileInference/BartikDesign.lean) · [Controls](oracle-clt/ProfileInference/BartikControls.lean) · [Weights](oracle-clt/ProfileInference/BartikRaw.lean) · [R calculations](output/chapter15-bartik.md) · [Notebook](report/chapter15-bartik.Rmd) · [Code](code/bartik_iv.R)

For Equations 1–4, let $M$ remove the regional controls using regional weights $p_\ell$. Write $s_{\ell k}$ for the share of industry $k$ and $g_k$ for its shock. For either $v=Y$ or $v=X$, form

$$
m_k=\sum_\ell p_\ell s_{\ell k},\qquad
L_k(v)=\sum_\ell p_\ell s_{\ell k}(Mv)_\ell.
$$

The regional instrument moment is $\sum_k g_k L_k(v)$. Theorem `sameFit` derives the equivalent two-stage regression from the projection equations. For each positive-mass industry we use $L_k(Y)/m_k$ and $L_k(X)/m_k$ and weight by $m_k$. Theorem `support` shows why a zero-mass industry contributes nothing with nonnegative shares and weights.

We can add a shock control $q$ without changing these moments for any regional response exactly when $Sq$ belongs to the regional control space. For a shock intercept, $Sq$ is the regional total of the included shares. With complete shares the total is one. With incomplete shares it can vary.

We reran the R book's simulation at `9068c14` and checked both regressions against the chapter data. The last two columns below include a shock intercept. The weighted column before them omits it. In the last two rows we held $X,Y$ fixed and used only the first ten industries to construct the instrument. In the final row we also controlled for their total share regionally.

| Instrument | Regional | Weighted | Weighted with intercept | Equal weights |
|---|---:|---:|---:|---:|
| Original | 0.5309 | 0.5309 | 0.5309 | 0.5368 |
| Modified | 0.7981 | 0.7981 | 0.7981 | 0.6901 |
| First ten | 0.5151 | 0.5151 | 0.5285 | 0.5291 |
| First ten with total | 0.5271 | 0.5271 | 0.5271 | 0.5278 |

### Which assumptions identify the slope?

[Two moments](oracle-clt/ProfileInference/BartikPopulation.lean) · [Expected first stage](oracle-clt/ProfileInference/BartikStage.lean) · [IV identification](oracle-clt/ProfileInference/BartikExample.lean) · [OLS comparison](oracle-clt/ProfileInference/BartikOLS.lean)

With fixed shocks, `shareMoment` gives the expected structural moment as $g'E[L(u)]$. Each share having zero expected loading suffices. Theorem `allWeights` shows that all these restrictions are necessary if we want validity for every fixed shock vector. For one vector, nonzero terms can cancel.

With fixed shares and disturbances, the expected moment is instead $E[g]'L(u)$. Theorem `shockCriterion` shows that it vanishes for every $u$ exactly when the regional controls absorb $S E[g]$. Neither result requires dividing by the realized first stage. Identification requires a nonzero expected first-stage moment.

We check Equations 5 and 7 by holding the 500 regional rows fixed and redrawing the 20 industry shocks. We center the columns of $S$ to obtain $F$. We use

$$
X=Fg+a,\qquad Y=0.5X+u,\qquad g\sim N(0,I_{20}).
$$

Here $a$ contains the confounder times 0.3 and the treatment noise. The disturbance $u$ contains the confounder and the outcome noise. In the modified design it also includes $0.6v$, where $v$ affects the first share. For the matched comparison we restore the original shares and keep the modified $a,u$. Comparing the matched and modified designs isolates the effect of changing shares.

For independent centered shocks with variances $v_k$, `expectedStage` gives

$$
E[(Fg)'X]=\sum_k v_k\|F_{\cdot k}\|^2.
$$

One varying share with positive shock variance suffices here. Theorem `identifies` gives 0.5 as the unique solution of the expected IV moment even when shares and disturbances are related. The realized IV ratio can still be imprecise. For a positive threshold $d$, `precision` bounds the chance of an error of at least $\varepsilon$ by the probability that the absolute first stage falls below $d$, plus the score variance divided by $(\varepsilon d)^2$.

For OLS, `olsRoot` gives the solution of the expected normal equation as

$$
0.5+\frac{a'u}{\|a\|^2+\sum_k v_k\|F_{\cdot k}\|^2}.
$$

This is a ratio of expected moments. With the original regional data, the expected treatment variance is 0.32202 and its expected covariance with the full disturbance is 0.30454. We get 1.44572, close to the book's calculation using 0.315 and 0.3. The stored draw gives 1.45085.

### What can twenty shocks tell us?

[Gaussian test](oracle-clt/ProfileInference/BartikStudent.lean) · [Inversion](oracle-clt/ProfileInference/BartikQuadratic.lean) · [Endpoints](oracle-clt/ProfileInference/BartikNormal.lean) · [Sign test](oracle-clt/ProfileInference/BartikSigns.lean)

For a proposed slope $t$, define $w(t)=L(Y)-tL(X)$. At the true slope this equals the fixed vector $L(u)$ even if treatment depends on every shock. Regress the shocks on their controls and $w(t)$. Suppose the controls absorb the shock mean, their regional exposures are controlled for, and the shocks have independent Gaussian errors with common positive variance. If $L(u)\ne0$, `coverage` gives an exact Student test. With only a shock intercept the residual degrees of freedom are $20-2=18$. This test imposes no lower bound on the observed first stage.

Let $g_\perp$ be the shocks residualized on the shock controls. For critical value $q$ and residual degrees of freedom $d$, `inversion` retains the slopes satisfying

$$
\bigl(g'w(t)\bigr)^2\le
\frac{q^2\|g_\perp\|^2}{d+q^2}\|w(t)\|^2.
$$

This is a quadratic inequality in $t$. The leading coefficient is positive exactly when the corresponding test with treatment as the response rejects zero. All three observed confidence sets are bounded. We checked the statistic at both endpoints.

Independently, `signSize` bounds rejection under independent fair shock signs conditional on fixed magnitudes and regional disturbances. We enumerated all $2^{20}$ patterns, counting ties. Both p-value columns test 0.5.

| Design | IV | Gaussian 95% set | Student p | Sign p |
|---|---:|---:|---:|---:|
| Original | 0.531 | [0.256, 0.782] | 0.807 | 0.728 |
| Matched | 0.512 | [0.226, 0.778] | 0.930 | 0.918 |
| Modified | 0.798 | [0.146, 1.346] | 0.323 | 0.553 |

### Why does one industry change precision so much?

[Score variance](oracle-clt/ProfileInference/BartikVariance.lean)

At the true slope write $r=L(u)$. With independent zero-mean shocks the score variance is $\sum_k r_k^2 v_k$. Theorems `nullVariance` and `uncertainty` give the expectation and variance of the estimate that uses the squared shocks.

$$
\widehat V=\sum_k r_k^2g_k^2,\qquad
E[\widehat V]=\sum_k r_k^2v_k,\qquad
\operatorname{Var}(\widehat V)=\sum_k r_k^4\operatorname{Var}(g_k^2).
$$

We need finite fourth moments in the last identity. Suppose we have only a few large loadings. We may estimate the variance quite poorly. In the matched design with unit variances we get 1.39% of the score variance from industry 1. In the modified design we get 77.78%. Then how did we get a Rotemberg weight of only 10.97% in the modified draw? We calculated its share of the first stage for the shocks we actually drew. For the variance we ask how much the score would vary if we drew the shocks again.

We drew 50,000 common sets of independent standard normal shocks across the three designs above. We checked the calculations against direct regional and weighted shock regressions on the stored draw and five new draws per design. The table reports coverage at 95%.

| Design | Regional IID | Shock HC0 | Null variance | Known variance | Student |
|---|---:|---:|---:|---:|---:|
| Original | 97.32% | 89.46% | 96.14% | 94.96% | 95.01% |
| Matched | 98.57% | 88.77% | 96.03% | 94.93% | 94.85% |
| Modified | 67.77% | 93.20% | 97.79% | 94.95% | 94.90% |

Regional IID uses the book's default standard error. Shock HC0 uses the weighted shock regression with an intercept and fitted residuals. The next two tests compare the null score with a normal critical value using $\widehat V$ and the known variance, respectively. Only the known-variance and Student columns have exact Gaussian guarantees here. Monte Carlo standard errors were at most 0.21 percentage points.

In the matched design 7.02% of estimates missed 0.5 by more than 0.25. With modified shares the fraction rose to 44.13%. Changing shares left the expected IV moment valid under this shock law, while making large errors more frequent. We used the book's simulated data. The two China shock examples marked `eval: false` and the `ShiftShareSE` implementation remain unchecked.

## Chapter 16. Recentered instruments

[Lean source](CausalEconometricsLean/Recentered.lean). Suppose all the industry shocks have the same expectation. To recenter Bartik we subtract this expectation times the sum of shares for the region. See commonShockMean. In linearExposureMean we take expectations one assignment at a time to get expected spillover exposure. We don’t need independent assignments for this. In recenteredMoment we multiply the recentered instrument by the error and get zero in expectation in each exposure stratum. We have finitely many assignments and assume the same conditional mean error for each one of positive probability. In the deworming example why did we change the paragraph after the regression table? Write x = (x − N/3) + N/3. In the outcome equation we just added 0.01N to −0.02N. So if we use x − N/3 as our regressor we have left out −0.01N. See dewormDensity. R reproduced the mean spillover estimates of −0.02351 for raw exposure, 0.02977 for recentered exposure and 0.03023 for raw exposure controlling for nearby pupils. The corresponding simulated interval coverages are 0%, 43% and 92%. For the trade-shock application, reshuffleBlockMean proves that when reshuffling preserves the shocks within a block and each industry has the same expected shock, that expectation equals the observed block mean. R reproduced the four regression estimates (−0.5964, −0.7117, −0.2667, −0.1436). Using 1,999 reshuffles per design, the randomization tests of zero gave p = 0.0365 and p = 0.2265 in book order.

For the trade application, `reshuffleComparison` shows why inverting the two-sided randomization test can give a disconnected confidence set. Each reshuffled slope and the observed slope are affine in the hypothesized effect $b$. Comparing their absolute values gives a quadratic inequality. For example, `reshuffleDisconnected` proves that $|b|\leq |2b-2|$ holds for $b\leq 2/3$ or $b\geq 2$. Its smallest and largest accepted grid points can therefore enclose rejected values. The chapter now counts contiguous runs on the grid in each design.

For the optimal-instrument equation, `optimalCenteredPrediction` checks why the centered treatment prediction gives the strongest standardized first stage within a fixed exposure stratum with equally likely shock assignments. For every centered candidate, its squared cross product with predicted treatment is bounded by its own sum of squares times the centered prediction’s sum of squares. Taking the centered prediction itself attains the bound. Comparison after dividing by the candidate sum of squares requires a nonconstant candidate.

In the two-zone trade example, `zoneExposureMoments` proves why only zone Q identifies the slope. Hold each zone’s baseline fixed across assignments and let its outcome change linearly with exposure. Its contribution to the recentered first stage is the variance of its exposure across assignments. Its contribution to the outcome moment is that variance times its own slope. P always has exposure 3, so its variance is zero. Q has exposures 0, 0 and 3 with equal probabilities, giving variance 2. R reproduced the raw slope of −1.1 and the recentered slope of −0.6. Even if P had a different slope, the recentered ratio would still recover Q’s slope.

Theorem `conditionalSchoolExposure` distinguishes two expectations in the deworming design. Exactly 25 of 75 schools are treated. Before learning a school's own assignment, its expected exposure is one third of nearby pupils. Conditional on that school being treated, the expected share at each other school is 24/74. Conditional on its being untreated, the share is 25/74. Across the 75 school locations the mean nearby pupil count is 3,440.08. Thus a treated school expects about 46.49 fewer treated pupils nearby than an untreated school at the same location, averaged over locations. Centering by the unconditional exposure removes the location-specific design mean but leaves this dependence on own assignment.

At the IV estimate the observed moment is zero. The R code counts ties, so every simulated absolute statistic counts if all statistics are defined. With the observed draw included, the p-value is exactly one. `reshuffleAtIV` verifies this calculation. The test accepts the IV estimate even when the grid skips it.

### When does recentering identify the slope?

Take Equations 1 and 2. Assume square-integrable variables. Write $W$ for the information in predetermined exposures and $G$ for the information in exposures and shocks. We require $W\subseteq G$. For a formula $z$ measurable given $G$, write $\mu=E[z\mid W]$. Under the book’s conditional mean restriction,

$$
E[z\varepsilon]=E[\mu E[\varepsilon\mid W]],\qquad
E[(z-\mu)\varepsilon]=0.
$$

The first expression isolates the contribution of predictable exposure. The second equality identifies the constant effect if $E[(z-\mu)x]\ne 0$. There is a converse if we require validity for every centered formula. Consider the difference between the two predictions of the error. Its moment with the error equals its own mean square. If that moment vanishes, the predictions agree almost surely. Validity of one instrument alone does not imply this conclusion.

In [FormulaSpace](oracle-clt/ProfileInference/FormulaSpace.lean) we use the fact that one projection space is inside the other. In [FormulaConditional](oracle-clt/ProfileInference/FormulaConditional.lean) we can use any probability law and write the two projections as conditional expectations.

For Equation 3, put $p=E[x\mid G]-E[x\mid W]$. For any nonzero centered formula $r$ with $E[r\mid W]=0$, put $c=E[rx]/E[r^2]$. [FormulaOptimal](oracle-clt/ProfileInference/FormulaOptimal.lean) proves

$$
E[p^2]-\frac{E[rx]^2}{E[r^2]}=E[(p-cr)^2].
$$

The right side is the exact loss in first-stage signal. When $p$ is nonzero, it attains the bound, and every tie is proportional to it. When $p$ is zero, no such formula is relevant. If $x$ itself is a known formula, $p=x-E[x\mid W]$. The bound alone does not rank sampling variances under arbitrary error laws. The additional error prediction and GLS steps mentioned after Equation 3 remain open.

### Why do the eligibility estimates differ?

Suppose the closed control space contains $\mu$ and uses only information in $W$. Then the population projection of $z$ on the controls is exactly $\mu$. [FormulaControl](oracle-clt/ProfileInference/FormulaControl.lean) derives the resulting IV slope. In any sample, including $\mu$ as a control also makes $z$ and $z-\mu$ interchangeable as instruments. If $z=x$, the first stage then fits $x$ exactly.

In the simulation we hold 10,000 incomes, states and disturbances fixed. Each of 50 states independently draws a threshold uniformly from $0.5,1,1.38,2$. Treatment is eligibility, which requires income strictly below the threshold. Equation 6 sets $Y=0.3X+u$. We compare IV using $X-\mu$ and an intercept with OLS using $X$, $\mu$ and an intercept.

Let $m$ be centered $\mu$, $d$ centered $X-\mu$ and $a=m'X/(m'm)$. The residual from regressing $X$ on the intercept and $\mu$ is $d-(a-1)m$. For nonzero denominators, the slope difference is

$$
\hat b_R-\hat b_C=(a-1)\frac{m'(Y-\hat b_C X)}{d'X}.
$$

In the opening two-stratum draw, the treated fractions match their design probabilities. The raw difference is 7 and the adjusted estimates are both 1. In the eligibility simulation $a$ ranges from 0.753 to 1.199. The median absolute slope difference is 0.0236. We verified the identity in all 1,000 draws.

### What does the national instrument lose?

For person $i$, let $x_i(t)$ be eligibility at threshold $t$ and $f(t)$ the national share eligible there. With fixed individual effects, the ratio of expected moments weights each effect by the within-person covariance of the instrument and eligibility across policies, normalized by the sum of these covariances. [FormulaCells](oracle-clt/ProfileInference/FormulaCells.lean) and [FormulaBinary](oracle-clt/ProfileInference/FormulaBinary.lean) give the weights. Both designs put zero weight on the 3,174 people whose eligibility never changes. For the others the recentered weights before normalization are $\mu_i(1-\mu_i)$. The national instrument gives nonnegative weights with average $\operatorname{Var}(f)$ across all people.

How much do we lose if we use one value for everybody in a state? In [FormulaLoss](oracle-clt/ProfileInference/FormulaLoss.lean) we draw a person and a threshold independently and average over both. We get

$$
E[\mu_i(1-\mu_i)]-\operatorname{Var}(f)
=E[(x_i(t)-\mu_i-f(t)+E[f])^2].
$$

I get 0.14075 using each person’s eligibility and 0.06347 using the national fraction. Subtract expected eligibility for each person. People still respond differently to the same rule. The difference between the two numbers measures how much.

### How much do the policy draws change the slope?

[FormulaCluster](oracle-clt/ProfileInference/FormulaCluster.lean) averages over all assignments by separating one state at a time. Let $H_s(t)$ be the sum in state $s$ of the design-centered instrument times the fixed error after removing the regression controls. At the true effect the score has variance $\sum_s E[H_s^2]$. Each expectation requires just four terms. [FormulaStage](oracle-clt/ProfileInference/FormulaStage.lean) derives the corrections to the expected first-stage cross product from estimating the intercept and the coefficient on $\mu$.

For recentered IV I get 0.0839 in the second column below and 0.0858 in the next one. For the approximation I divided the exact standard deviation of the score by the expected first-stage cross product. In each draw I divide by the cross product for that draw.

| Estimator | Mean | Approx. SD | Draw SD | Coverage |
|---|---:|---:|---:|---:|
| OLS | 0.6368 | | 0.0487 | 0.000 |
| National IV | 0.3022 | 0.1599 | 0.1666 | 0.937 |
| Recentered IV | 0.3001 | 0.0839 | 0.0858 | 0.927 |
| OLS with $\mu$ | 0.3004 | 0.0778 | 0.0796 | 0.935 |

The [R calculation](output/chapter16-formula.md) reruns `ri-mc` and checks the book cache. We reconstructed all 4,000 estimates and state-clustered standard errors from individual observations. Coverage uses the book’s multiplier 1.96 and describes these draws. [Notebook](report/chapter16-formula.Rmd) and [R functions](code/formula_eligibility.R).

### What does a reshuffle hold fixed?

Suppose I have the list of shocks for a block. I leave the shares and controls alone. For Equations 4 and 5 I assign the industry labels to the shocks at random giving every permutation the same probability. Switch the labels of any two industries in that block. I still have an equally likely permutation, even if the two shocks happen to be the same. So I have the same expected shock for every industry. Add up these expectations. We have to get the original sum so each one has to be the block mean. See [RedrawBlocks](oracle-clt/ProfileInference/RedrawBlocks.lean).

Let $S$ be the share matrix, $g$ the shocks and $\bar g$ the vector of block means. The instrument splits as

$$
B=S\bar g+S(g-\bar g).
$$

For period blocks the first term is manufacturing share times the period mean in each row. For sector-period blocks it depends on the sector mix. In coordinates scaled by the square roots of the regression weights, write $M$ for residualization on the controls. [RedrawMoment](oracle-clt/ProfileInference/RedrawMoment.lean) proves

$$
E[(MB)'u]=(MS\bar g)'u.
$$

This vanishes for every fixed error vector exactly when the controls span $S\bar g$. For necessity take $u=MS\bar g$. The condition can be stronger than needed for any one error vector.

In [RedrawZones](oracle-clt/ProfileInference/RedrawZones.lean) we do this for just two zones. If the shares vary in each period how could I fit two different slopes with one coefficient on the manufacturing share? For the actual 1,444 rows I used each expected instrument in turn as my left hand side variable. I saved the weighted residual sum of squares from the base regression. I then added the controls and divided the new sum by the one I saved.

| Added controls | Period mean | Sector means | IV slope |
|---|---:|---:|---:|
| None | 1.000 | 1.000 | −0.712 |
| ADH share | 0.530 | 0.646 | −0.596 |
| One slope on constructed share | 0.436 | 0.590 | −0.489 |
| Share by period | 0 | 0.298 | −0.267 |
| Expected sector instrument | 0.298 | 0 | −0.144 |
| Both preceding controls | 0 | 0 | −0.132 |

Read across the row for the expected sector instrument. This is the single variable we add for design 2. We have accounted for all of its variation but we still have 29.8% left for design 1. Go up one row and we have the reverse. So even though we form sectors within periods the two control spaces don’t nest. I also tried a common slope on the constructed share and putting in both controls together. We can’t use this table to decide which assignments were exogenous.

### Can a grid miss part of the confidence set?

Yes. Suppose I find one run of points where I don’t reject. There could be another whole interval between two points on my grid as in the disconnected example above. With the same reshuffles I can check the whole real line.

Under the sharp null, $Y-bX$ stays fixed across assignments. We require uniform shock labels within the permitted permutation group conditional on that adjusted response, the fixed design and the block multisets. Independent uniform reshuffles of the observed labels then give a valid rank test. [RedrawGroup](oracle-clt/ProfileInference/RedrawGroup.lean) proves this by a bijection. Given the observed permutation, each new labeling determines exactly one relative permutation. The argument allows repeated assignments and counts ties. Conditional mean exogeneity alone does not establish this symmetry.

Write $a,c$ for the coefficients on the instrument in the outcome and treatment regressions with the same controls. Write $f_j,h_j$ for the corresponding coefficients after reshuffle $j$. [RedrawTrade](oracle-clt/ProfileInference/RedrawTrade.lean) derives the weighted regression comparison

$$
|a-bc|\leq |f_j-bh_j|.
$$

A weak first stage does not invalidate the rank test. We use a separate condition to simplify inversion. In both applications $c>\max_j |h_j|$. Each comparison therefore holds on the closed interval between

$$
\frac{a-f_j}{c-h_j}\qquad\text{and}\qquad \frac{a+f_j}{c+h_j}.
$$

All intervals contain $a/c$. With 1,999 reshuffles plus the observation, $p>0.05$ requires at least 100 successful comparisons. [RedrawInterval](oracle-clt/ProfileInference/RedrawInterval.lean) and [RedrawInvert](oracle-clt/ProfileInference/RedrawInvert.lean) prove that the 100th smallest lower endpoint and the 100th largest upper endpoint give the full set, including ties.

| Blocks | $c$ | $\max_j \lvert h_j\rvert$ | Lower | Upper | $p(0)$ |
|---|---:|---:|---:|---:|---:|
| Period | 0.610 | 0.335 | −0.526490 | −0.015121 | 0.0365 |
| Sector by period | 0.608 | 0.423 | −0.418125 | 0.107280 | 0.2265 |

I checked all 3,998 reshuffles. We kept the shocks in their blocks every time and got a positive sum of squares for every residual instrument. To check the counts at the endpoints I read the floating-point cross products from the regressions as exact fractions. I got agreement at all 5,002 grid points. We invert the two Monte Carlo tests on the continuum. Draw a different set of permutations and we can get different endpoints.

### How do shared neighbors affect school exposure?

In Equations 7 and 8, hold locations, enrollment and errors fixed. Draw exactly 25 of 75 schools uniformly. Let $H_{ij}$ count pupils in thousands at school $j$ if it is another school within 3 km of school $i$, and zero otherwise. Then $X=HD$ is treated exposure and $N=H\mathbf{1}$ is density. The simulation generates

$$
Y=0.05D+0.03X-0.02N+\eta.
$$

Each assignment indicator has variance $2/9$. Its covariance with the sum of all indicators is zero because this sum is fixed. Symmetry makes its 74 off-diagonal covariances equal. [RedrawPair](oracle-clt/ProfileInference/RedrawPair.lean) and [RedrawCovariance](oracle-clt/ProfileInference/RedrawCovariance.lean) therefore give

$$
V=\operatorname{Cov}(D)=\frac{2}{9}\frac{75I-\mathbf{1}\mathbf{1}'}{74},
\qquad \operatorname{Cov}(X)=HVH'.
$$

Suppose two schools have no neighbors in common. Even then we have to assign a fixed number of schools so their exposures can be dependent. Of course they may also have the same treated neighbors. In [RedrawConditional](oracle-clt/ProfileInference/RedrawConditional.lean) we get both conditional means above by uniform permutation. In [RedrawExample](oracle-clt/ProfileInference/RedrawExample.lean) we have two schools. Pool the six observations and we get zero for the raw slope and 0.03 for recentered IV. Of the schools in the full simulation 11 have no neighbors. Their exposures never change.

### Can we test the spillover alone?

The joint test proposes direct and spillover effects $(a,b)$. We remove these effects and regress the adjusted outcome on an intercept and density. Under the null the residual $r$ stays fixed. With $L=[r,H'r]$, the direct and spillover scores are $L'(D-\mathbf{1}/3)$ and their covariance is $L'VL$. We rank their squared length after scaling by this covariance. [RedrawSchool](oracle-clt/ProfileInference/RedrawSchool.lean) proves the rejection bound for any fixed statistic of the adjusted outcome and assignment.

We want to test for spillovers without saying how large the direct effect is. I took every third school by ID starting at 1. This gives 1, 4, 7 and so on up to 73. Use the outcomes of only these 25 schools. Leave their assignments alone and shuffle the treatment labels on the other 50. If

$$
Y_i=u_i(D_i)+bX_i
$$

holds there under every allowed assignment, $Y_i-bX_i$ stays fixed. Each school may have its own direct effect. We rank the absolute association of the adjusted responses with exposure from the other 50 schools, centered at its conditional mean. [RedrawOrbit](oracle-clt/ProfileInference/RedrawOrbit.lean) and [RedrawFocal](oracle-clt/ProfileInference/RedrawFocal.lean) prove validity when the original assignment comes from the full design and redraws use the restricted group.

For each of our 1,000 assignments I did 999 more shuffles for each test. At 5% I rejected the true pair 4.0% of the time. With the focal schools I rejected the true spillover 5.1% of the time. In return for leaving the direct effect unspecified I gave up most of the outcomes. Even testing zero spillover I rejected only 9.1% of the time. The rejection bound averages over both the initial draw and the reshuffles. We used the simulated design here. The schools in the original study were assigned differently.

In the [replication](output/chapter16-redraw.md) I fitted the four trade regressions and 3,000 school regressions. I checked the clustered and robust standard errors too. For the schools I also wanted to see how close I came to the exact score covariance if I just took the covariance over draws. See the [R notebook](report/chapter16-redraw.Rmd) and [functions](code/assignment_redraw.R).

## Chapter 17. Poisson IV

[Lean source](CausalEconometricsLean/PoissonIV.lean). How close is the generalized residual to the correction we need for Poisson? In equations 10–11 take logs of the Terza correction. In terzaTangent we differentiate at zero dependence and get the derivative of the probability of the observed arm divided by the probability itself. For probit plug in the two normal tail probabilities. We get the generalized residual. At zero dependence we have no error at all. This is the exception in terzaNull to the strict inequalities in equation 12b. For treatment use the probit index and the dependence parameter as they are. For control change the signs of both. We prove in terzaNormalRemainder that at any real index and any nonzero dependence parameter we come out too low in the linear approximation but by less than half the square of the parameter. We obtain strict bounds for the inverse Mills derivative using the standard normal density and cdf, truncated moments and lower-tail limits. For logit in equation 12 we get the response less its probability if the probability lies strictly between zero and one.

Theorem `poissonUnitIntercept` checks the boundary of the fixed-effect profiling formula. With a positive unit count total $T$ and positive sum $S$ of the fitted means before adding the unit intercept, the score has the unique finite root $\log(T/S)$. When all the unit’s counts are zero, every decrease in its intercept raises its log likelihood. Recreating the chapter’s 500-unit panel with seed 123 gave 13 such units, accounting for all 65 rows omitted in the naive fixed-effects Poisson regression.

Theorem `terzaArmIntegral` derives the exact Terza correction from the latent standard normal density. Weighting that density by $\exp(\rho v)$ gives $\exp(\rho^2/2)$ times a unit-variance normal density with mean $\rho$. Integrating over the observed treatment arm and dividing by its original probability gives the conditional multiplier. For treatment the shifted probability is $\Phi(\eta+\rho)$, and for control it is $1-\Phi(\eta+\rho)$. This explains why both tails in the exact correction must use the shifted index.

For the first-stage discussion, `discordantLogit` shows exactly why conditional logit removes a unit intercept. Given two conditionally independent logit observations with a common intercept and exactly one success, the conditional probability it occurs first is exp(x₁)/(exp(x₁) + exp(x₂)), where each x is the corresponding linear index excluding the intercept. The unit intercept cancels. The unconditional probabilities at each date still depend on that intercept. The revised chapter explains why conditional-logit slopes alone cannot supply the observation-specific probabilities needed for its generalized residual.

For equation 14, `panelRatioMoment` proves the panel moment within a finite distribution conditional on the instrument history and individual effect. Divide each outcome by its own period’s exponential index. The difference is the individual effect times the difference in period errors, so equal conditional error means suffice. The alternative quasi-difference multiplies that error difference by the earlier exponential index. In two equally likely states, take the earlier errors as (0, 2), the later errors as (1, 1), the earlier exponential indices as (1, 2), and the individual effect, instrument and later index all equal to one. Both periods have mean error one. R gives a mean ratio difference of zero and a mean quasi-difference of −0.5.

For the two-period comparison following equation 14, `panelWeightedDifference` identifies the source of the bias. Within a fixed instrument history and unit effect, suppose the two errors have equal means. Multiplying their difference by the earlier index multiplier gives a moment equal to the conditional covariance of that multiplier with the error difference. In the two-state example the covariance is −0.5. Equal error means alone therefore justify only the unweighted difference.

### Which mean restriction justifies the control function?

In Equations 1–4 write $D$ for treatment, $Z$ for all first-stage regressors and $X$ for the included controls. Let $V=D-Z\pi$, $C=\rho V+E$ and $I=X\delta+\alpha D+\rho V$. Equation 1 specifies the mean given $X,D,C$. Equation 2 adds information. For the derivation we assume the structural mean still holds given $Z,D,V,C$.

With $G$ the information in $Z,D,V$, [PoissonCFMean](oracle-clt/ProfileInference/PoissonCFMean.lean) proves, under the stated integrability conditions,

$$
E[Y\mid G]=\exp(I)E[\exp(E)\mid G].
$$

The augmented mean equals $\exp(I+k)$ exactly when the last factor is $\exp(k)$. A constant shifts the intercept. A factor constant within unit can shift a free unit intercept. With the normalization $k=0$, we can drop information from $G$ as long as $I$ remains observable. This gives Equation 4.

Why strengthen Equation 1? Let $Z,V$ be independent uniform draws from $-1,0,1$. Set $D=Z+V$ and $C=E=0$. The counts in increasing order of $Z$ and $V$ are

$$
Y=\begin{pmatrix}1&2&0\\0&1&2\\2&0&1\end{pmatrix}.
$$

Every row and column has mean one. So does every group with the same $D$. Equation 1 holds with all coefficients zero. But $D,V$ reveal the cell and $E[(Y-1)DV^2]=2/9$. The predicted mean of one fails after conditioning. [PoissonCFExclusion](oracle-clt/ProfileInference/PoissonCFExclusion.lean) verifies the first mean for every test function of treatment and exhibits this failure.

### What does joint normality buy us?

Joint normality of $C,V$ gives independence of the projection residual from $V$. The continuous-treatment paragraph also needs to address $Z$. Take independent standard normals $E,V$, set $C=E$ and choose $Z=\cosh E$. Then $C,V$ are jointly normal and $V$ is independent of $Z$. Yet

$$
E[E\mid Z]=0,\qquad E[\exp(E)\mid Z]=Z.
$$

The signs cancel in the first mean. In the second they average to the hyperbolic cosine. [PoissonCFSymmetry](oracle-clt/ProfileInference/PoissonCFSymmetry.lean) proves the test-function identities. [PoissonCFGaussian](oracle-clt/ProfileInference/PoissonCFGaussian.lean) gives the covariance of $\exp(E)$ and $Z$ as $(\exp(1)-1)^2/2$. Independence of the pair $(C,V)$ from $Z$ together with joint normality of the pair suffices. The later threshold model explicitly adds this independence.

[PoissonCFNull](oracle-clt/ProfileInference/PoissonCFNull.lean) separates two null hypotheses. A correctly specified conditional mean without a residual makes the population score zero for any fixed observable residual direction with the required moments. A zero linear projection coefficient alone is insufficient. Let $Z,V$ be independent fair signs, $D=Z+V$, and let the omitted error equal a fair sign times $\log 2$ when $Z=1$ and zero otherwise. Its conditional mean is zero. Its exponential moment is $5/4$ or one. Writing $k=\log(5/4)/2$, we obtain

$$
\log E[Y\mid D,V]=k+(\alpha+k)D-kV.
$$

The residual coefficient is $-0.11157$ even though the linear projection coefficient is zero. The score result alone does not prove a sampling law for the fitted test.

### Can a discrete treatment have an independent residual?

For binary treatment let $p$ be the conditional treatment probability and $t$ the fitted first-stage index. Under overlap the residual takes values $-t$ and $1-t$, with probabilities $1-p$ and $p$. [PoissonCFBinary](oracle-clt/ProfileInference/PoissonCFBinary.lean) proves that two conditional laws agree only if both $t$ and $p$ agree, unless both laws are point masses at the same value. Equal variances alone cannot distinguish $p=1/4$ and $p=3/4$.

The last sentence after the quotation following Equation 5 goes too far. With perfect prediction a binary residual can vanish everywhere. For a count, let $D=Z+B$ with $Z,B$ independent fair binary draws. The conditional mean rises by one with $Z$ and the residual $B-1/2$ is independent of $Z$.

There is a separate restriction even if we only ask for exponential moments. Suppose $V=D-p$ and the residual multiplier given $D,Z$ is constant. For $E[\exp(C)\mid Z]$ also to be constant, so must

$$
M(p)=(1-p)e^{-\rho p}+p e^{\rho(1-p)}.
$$

[PoissonCFSupport](oracle-clt/ProfileInference/PoissonCFSupport.lean) proves $M(1/2)^2-M(1/4)M(3/4)=e^{-\rho}(e^\rho-1)^2/16$. At these three propensities the two restrictions force $\rho=0$.

### Why do unit means reproduce the within fit?

I find it useful to check the linear case first. Keep the residual from the first stage. Add it to the controls and regress treatment on this longer list. What is the residual in this regression? Take the fitted values from the first stage and regress them on just the controls. We get exactly the same residual. See [PoissonCFLinear](oracle-clt/ProfileInference/PoissonCFLinear.lean) for the 2SLS equality with arbitrary spaces of controls and first-stage regressors. We need variation left in fitted treatment to get the treatment slope. To estimate the slope on the first-stage residual as well we need this residual to be nonzero.

Let $U$ be the space of unit indicators, $S$ the first-stage regressor space and $P_U$ the projection onto $U$. Mundlak regression uses $S+P_US$. [PoissonCFUnits](oracle-clt/ProfileInference/PoissonCFUnits.lean) identifies this projection with observed unit means, including in unbalanced panels. [PoissonCFWithin](oracle-clt/ProfileInference/PoissonCFWithin.lean) proves

$$
v_{\rm FE}=(1-P_U)v_{\rm M}.
$$

The residuals differ by a unit effect. If the outcome regression absorbs $U$, [PoissonCFProfile](oracle-clt/ProfileInference/PoissonCFProfile.lean) proves equality of the attainable Poisson losses at every slope vector. This gives the same set of minimizers even if uniqueness has not been established.

Look at the first row of the table. I get 0.80752 twice. If I leave out the mean of the excluded instrument I get 0.83504. I used the same 500 units and five dates as in the book, took the latent treatment index for the continuous treatment and drew new Poisson counts keeping the outcome coefficients and errors. Do we need five observations on everybody to get the same coefficient with both means as we do with the within estimator? I dropped the last date for every even numbered unit and took the means again. I now get 0.80259 both ways. Leave out the instrument mean and I get 0.83297.

| Panel | Within | Both means | Omit instrument mean |
|---|---:|---:|---:|
| Balanced | 0.80752 | 0.80752 | 0.83504 |
| Unbalanced | 0.80259 | 0.80259 | 0.83297 |

Why did omitting a mean change the treatment coefficient but leave fitted outcomes unchanged? With one excluded instrument the augmented index after absorbing the other regressors is $(b+r)D-r\pi Z$. Changing the first-stage slope $\pi$ can preserve $b+r$ and $r\pi$ while changing $b$. [PoissonCFScale](oracle-clt/ProfileInference/PoissonCFScale.lean) gives both directions under rank. The numerical discrepancies in fitted means stayed below $4\times10^{-10}$.

### What identifies the profiled Poisson slope?

For a true log mean $I$ and candidate $J$, [PoissonCFRisk](oracle-clt/ProfileInference/PoissonCFRisk.lean) shows that the expected excess loss is

$$
E[\exp(I)\{\exp(J-I)-1-(J-I)\}].
$$

It vanishes exactly when the indices agree almost surely. This uses the conditional mean, with no Poisson variance assumption. For unit total $T_i$ and index $q_{it}$ excluding the unit intercept, [PoissonCFRow](oracle-clt/ProfileInference/PoissonCFRow.lean) derives the profiled loss up to a data constant,

$$
T_i\log\sum_t\exp(q_{it})-\sum_t Y_{it}q_{it}.
$$

What if we add the same number to a person’s index at every date? For a positive total count this is just the case where the loss changes by exactly the first-order term. We differentiate along any direction in [PoissonCFDeviance](oracle-clt/ProfileInference/PoissonCFDeviance.lean). If all the counts for a person are zero we get no contribution. So we need variation left after removing individual constants for people with positive totals to identify the slopes.

We reran the book’s binary example. The latent index is $0.8Z+0.5X+C_i+V$, the observed treatment indicates a nonnegative index, and the log outcome mean is $0.5+0.8D+0.4X+A_i+0.2V$. The naive slope was 1.03459. We compared two cluster bootstraps on the same 499 samples of whole units.

| Coefficient | Estimate | IID SE | First stage fixed | Both stages refit |
|---|---:|---:|---:|---:|
| Treatment | 0.70511 | 0.05283 | 0.05269 | 0.05529 |
| Residual | 0.24952 | 0.03383 | 0.03764 | 0.03897 |

A separate probit and Newton solver reproduced both coefficients in the original fit and all 499 refits within $2.2\times10^{-6}$. The comparison checks the calculations. Bootstrap validity, the fitted exogeneity test’s limiting law and consistency with a generated residual require further arguments.

[Rendered checks](output/chapter17-control.md), [R notebook](report/chapter17-control.Rmd), [functions](code/poisson_control.R) and [wording changes](output/chapter17-control.patch). We checked the changes against R book commit `9068c14`.

### When is the Terza correction exact?

In Equations 6–9, let $D=1\{\eta+V\ge0\}$, $s=2D-1$ and $V$ be standard normal conditional on the covariates. Write $a$ for the outcome index including treatment and any unit effect. Suppose that within the observed treatment arm the mean given $V=v$ is $\exp(a+rv)$. In a panel we need the corresponding truncated law and mean given the full design and treatment history.

$$
\begin{aligned}
P(D=d\mid\eta)&=\Phi((2d-1)\eta),\\
k(D,\eta,r)&=\tfrac12 r^2+\log\Phi(s(\eta+r))-\log\Phi(s\eta).
\end{aligned}
$$

The observed mean is $\exp(a+k)$. [TerzaLaw](CausalEconometricsLean/TerzaLaw.lean) proves the two arm integrals, including their denominators. Weighting the two multipliers by their arm probabilities recovers $\exp(r^2/2)$. The common term $r^2/2$ can be absorbed by the intercept.

The original chapter required joint normality for the exact correction. We can weaken that assumption. Take $C=rV+E$, where $\exp(E)$ independently equals $1/2$ or $3/2$ with equal probability. The difference $C-rV$ takes two distinct values, which rules out a jointly normal pair. [TerzaMixture](CausalEconometricsLean/TerzaMixture.lean) proves that averaging the intensity still gives the same observed mean. The average squared intensity acquires a factor of $5/4$. At $r=0$, conditionally Poisson draws therefore have variance $\exp(a)+\exp(2a)/4$ after mixing. The correction specifies a mean and permits overdispersion.

### Which changes in the offset can the controls absorb?

Let $U$ be the space spanned by the controls, treatment and fixed effects. Two loadings $r,t$ can give identical fitted means precisely when $k(r)-k(t)\in U$. If the index is constant within each arm, an intercept and treatment coefficient absorb every change. If two rows in the same arm agree on all outcome regressors and differ in the probit index, their offset difference is strictly monotone in the loading. [TerzaRank](CausalEconometricsLean/TerzaRank.lean) proves both cases.

For a general design, [TerzaWeights](CausalEconometricsLean/TerzaWeights.lean) uses a contrast $w$ orthogonal to $U$ with $\sum_j|w_j|=1$. If $w^\top k'(r)>0$ throughout the search interval, no two loadings fit the same means. Each offset derivative is 1-Lipschitz. Thus it suffices to check that the contrast derivative exceeds the covering radius on a grid. [TerzaPopulation](CausalEconometricsLean/TerzaPopulation.lean) proves that the conditional expected Poisson loss attains its minimum only at the true log means when the model is correct. The contrast then identifies $r$ and the linear index. Uniqueness of the coefficients also requires a full-rank parametrization.

### How does estimating the probit index affect the bound?

For Equations 10–12b write $g(D,\eta)=s\phi(s\eta)/\Phi(s\eta)$. [TerzaIndex](CausalEconometricsLean/TerzaIndex.lean) gives $k'(t)=t+g(D,\eta+t)$ and extends the bound at zero to any center $t$.

$$
0\le k(r)-k(t)-k'(t)(r-t)\le (r-t)^2/2.
$$

[TerzaSensitivity](CausalEconometricsLean/TerzaSensitivity.lean) proves that changing the index alone changes the log correction by at most $|r|\,|\hat\eta-\eta|$. Combining the two bounds gives

$$
|k(D,\eta,r)-r g(D,\hat\eta)|
\le r^2/2+|r|\,|\hat\eta-\eta|.
$$

These bounds compare corrections at the same loading. They do not bound the change in the treatment slope when we refit the model.

### How do we check the whole profile?

For observed counts $y$, write $L(a,r)$ for the sum of $\exp(z_j)-y_j z_j$ at $z=a+k(r)$, with $a\in U$. Choose positive means $m$ such that $u=m-y$ is orthogonal to $U$. At center $t$ define

$$
B(t)=\sum_j m_j(1-\log m_j)+u^\top k(t).
$$

For any $a\in U$ and $|r-t|\le b$, [TerzaBound](CausalEconometricsLean/TerzaBound.lean) gives

$$
L(a,r)\ge B(t)-b|u^\top k'(t)|-\frac{b^2}{2}\sum_j(y_j-m_j)_+ .
$$

The tangent to the exponential removes $a$ by orthogonality. Only negative entries of $u$ require the upper bound on the Taylor remainder. If $m$ fits the center and satisfies the scores, $B(t)$ is the minimized loss there. [TerzaSearch](CausalEconometricsLean/TerzaSearch.lean) proves that discarding cells with a lower bound above a candidate loss preserves every equally good or better fit.

### What changes on the book’s panel?

We use the 500 units and five dates described above. We hold the covariates, treatment histories and unit effects fixed. First we replace counts by their means given this information. Then we use the realized counts. We estimate the probit on all 2,500 rows. Only the 487 units with positive totals contribute to the realized slope fit. Both outcome regressions include treatment, $X$, unit effects and time effects.

| Response | Probit index | Exact treatment slope | Linear approximation | Exact loading |
|---|---|---:|---:|---:|
| Conditional mean | True | 0.80000 | 0.80796 | 0.20000 |
| Conditional mean | Fitted | 0.79686 | 0.80385 | 0.20028 |
| Count | True | 0.69425 | 0.71295 | 0.25838 |
| Count | Fitted | 0.68922 | 0.70511 | 0.25943 |

At the true loading of 0.2 I get 0.0200 for the largest absolute log error just from approximating the correction. Use the fitted index too and I get 0.0439. Would we get back to 0.8 if we used the true index and the exact count model? We still get 0.69425. So we can’t attribute the whole difference to the approximation.

For the count fit with the estimated index, we residualized $g$ against $U$ and normalized it to get $w$. The smallest contrast derivative on 401 grid points was 0.32749, well above the covering radius of 0.005. The search over $[-2,2]$ ended with 58 cells. Six remained competitive, all within $[0.259424,0.259436]$. The largest score imbalance was below $6\times10^{-13}$. Lean assumes exact balance. The endpoints come from floating-point calculations. An independent `fepois` profile agreed on the loading within $1.4\times10^{-8}$.

I used the same 499 resamples of units for both fits. I get 0.05857 for the standard deviation of the treatment slope with the exact fit and 0.05529 for the linear approximation. Subtract the estimates within each pair and I get 0.00913 for the standard deviation of the difference. We solved the profile score equation each time. We haven’t established a global optimum in every resample or validity of this bootstrap.

[Rendered calculations](output/chapter17-terza.md), [R notebook](report/chapter17-terza.Rmd), [functions](code/terza_profile.R) and [edits](output/chapter17-terza.patch). The simulations use R book `9068c14`.

### What does the multiplicative IV moment require?

In Equation 13 let $I$ include the endogenous treatment $D$ and the included controls. Let $G$ contain the instruments. We assume that the structural mean holds given the larger information set $H$, which contains $G$, the index and the omitted variable $C$. For integrable outcomes and ratios,

$$
E[Y\mid H]=\exp(I+C)
\quad\Longrightarrow\quad
E[Y\exp(-I)\mid G]=E[\exp(C)\mid G].
$$

[CountIVMean](oracle-clt/ProfileInference/CountIVMean.lean) divides at $H$ and then averages at $G$. If the right side is one, every $G$-measurable instrument with integrable products gives the moment in Equation 13. This argument does not use a treatment model.

Equation 1 conditions on fewer variables. Take eight equally likely observations. Read each row from left to right.

| Instrument | Treatment | Counts in example 1 | Counts in example 2 |
|---|---|---|---|
| 0 | 0, 0, 0, 1 | 0, 0, 0, 1 | 1, 1, 1, 3 |
| 1 | 0, 1, 1, 1 | 4, 1, 1, 1 | 3, 1, 1, 1 |

In example 1, $I=C=0$. Each treatment group has mean one, yet $E[Z(Y-1)]=3/8$. The normalization of $\exp(C)$ cannot repair the failure of exclusion.

In example 2 the treatment rate rises from $1/4$ to $3/4$. Each arm contributes three counts within each instrument group. For any slope $a$ set

$$
b=\log\{3(1+\exp(-a))/4\},\qquad C=\log Y-b-aD.
$$

Then $Y=\exp(b+aD+C)$ and $E[\exp(C)\mid Z]=1$. [CountIVExamples](oracle-clt/ProfileInference/CountIVExamples.lean) proves both examples. The second satisfies the stronger structural mean and the instrument moments for every slope. Variation in treatment rates alone does not identify the slope.

### Which instrument dates are valid?

In Equation 14 let $R_t=Y_t\exp(-I_t)=M u_t$, where $M$ is the unit effect. If $E[u_j\mid G_j]=1$ and $M$ is known at $G_j$, the ratio has conditional mean $M$. For $s<t$ and $G_s\subseteq G_t$, [CountIVPanel](oracle-clt/ProfileInference/CountIVPanel.lean) gives

$$
E[R_t-R_s\mid G_s]=0.
$$

Under strict exogeneity we use the full instrument history at both dates. Under predeterminedness we use the history through $s$. To see the distinction, take $M=1$, $u_s=0$ or $2$ with equal probabilities, $u_t=1$, $Z_s=1$ and $Z_t=u_s/2$. Both conditional error means equal one at their own dates. The moment using $Z_s$ is zero. Using $Z_t$ gives $-1/2$.

Take any weights we can calculate from the history. As long as they add up to zero for each person we get a mean score of zero in [CountIVWithin](oracle-clt/ProfileInference/CountIVWithin.lean) under strict exogeneity and integrability. In particular,

$$
\sum_t (Z_t-\bar Z)R_t
=\frac1T\sum_t\sum_s Z_t(R_t-R_s).
$$

We can multiply all the ratios by the same positive number and still have zero moments. This is why we can’t identify a common intercept.

### Why does the earlier multiplier matter?

We return to the five-date simulation above. Let $\eta_s$ denote the earlier probit index and $M=\exp(0.5+A_i+0.02)$ the mean ratio given covariates and the unit effect. We average over treatment shocks and counts. With the covariate slope fixed at 0.4, the expected ratio at a candidate treatment slope $a$ is

$$
M\{1+(\exp(0.8-a)-1)\Phi(\eta_s+0.2)\}.
$$

[TerzaInstrument](CausalEconometricsLean/TerzaInstrument.lean) derives the shifted probability from the normal arm integrals. Two distinct indices give equal expected ratios only at $a=0.8$. The same shift explains the failure of the alternative quasi-difference. Write $I_s=0.8D_s+0.4X_s$. At the true slopes the conditional mean of $\exp(I_s)(R_t-R_s)$ for $s<t$ is

$$
M\exp(0.4X_s)(\exp(0.8)-1)
\{\Phi(\eta_s)-\Phi(\eta_s+0.2)\}<0.
$$

The later shock is independent of earlier treatment. The earlier shock helped determine that treatment. Across 2,000 adjacent pairs the conditional prediction averaged $-0.19721$. The realized quasi-difference averaged $-0.16839$. The simple ratio difference averaged $-0.01503$ against a prediction of zero.

### When does GMM give a finite slope?

Hold the other slopes fixed. Write $A_j$ and $B_j$ for the untreated and treated parts of moment $j$ before applying the treatment adjustment. For $q=\exp(-a)>0$, the moment is $A_j+qB_j$. With fixed nonnegative weights $w_j$ the unconstrained minimum of the weighted sum of squares occurs at

$$
q_*=-\frac{\sum_j w_j A_j B_j}{\sum_j w_j B_j^2}.
$$

[CountIVFit](oracle-clt/ProfileInference/CountIVFit.lean) proves that a zero denominator gives a flat criterion. With a positive denominator, $q_*>0$ gives the unique finite slope $-\log q_*$. If $q_*\le0$, increasing the slope strictly decreases the loss. [CountIVLimit](oracle-clt/ProfileInference/CountIVLimit.lean) proves eventual existence and almost sure consistency for valid, identified moments with integrable contributions sampled independently and identically across units.

We fit all 500 units. Within each unit we centered $Z$ and $X$ across the five dates. The centered and ordered-pair scores agreed within $3\times10^{-14}$. Keeping the covariate slope at 0.4 and replacing both moments by their conditional expectations recovered 0.8.

| Realized counts | Treatment slope | Covariate slope | Treatment SE |
|---|---:|---:|---:|
| Centered $Z$ | 0.70673 | 0.4 fixed | 0.09660 |
| Centered $Z,X$, equal weights | 0.70390 | 0.4 fixed | 0.07367 |
| Centered $Z,X$, both slopes fitted | 0.70631 | 0.39910 | 0.09169 |

For the last row, write the moments as $A+qB$ and $C+qD$ at each candidate covariate slope. A common root requires $AD-BC=0$. [CountIVJoint](oracle-clt/ProfileInference/CountIVJoint.lean) proves recovery when $B\ne0$ and $-A/B>0$, and uniqueness when the determinant is strictly increasing. The derivative bounds were positive on 21 cells covering $[-2,2]$. This range and the floating-point checks are numerical choices. A separate Newton solve agreed within $10^{-12}$. The table uses unit sandwich standard errors.

### What if rank fails?

Hold the other slopes fixed. With one moment I can try each possible value of the slope and keep it if I don’t reject a mean of zero. In [CountIVCoverage](oracle-clt/ProfileInference/CountIVCoverage.lean) we get pointwise asymptotic coverage if the scores at the true value are iid across units with finite positive variance. By [CountIVQuadratic](oracle-clt/ProfileInference/CountIVQuadratic.lean) we keep a value if

$$
n(\bar A+q\bar B)^2
\le z^2(s_A^2+2q s_{AB}+q^2s_B^2),
$$

where $z$ is the normal critical value and the sample covariances use divisor $n-1$. This test never divides by $\bar B$. Inverting the centered $Z$ moment with the covariate slope fixed at 0.4 gave a 95% confidence set of $[0.48649,0.87994]$. The theorem does not cover the joint sandwich interval.

We checked coverage in 2,000 paired samples of 500 independent draws from the eight cells above. The unidentified design used example 2. The identified design used counts $(1,2,1,2)$ in each instrument group. We used $2Z-1$ as the weight and zero as the true treatment slope. Coverage was 94.70% without identification and 95.25% with identification. Without identification, 87.15% of the sets contained every real slope.

[Rendered calculations](output/chapter17-gmm.md), [R notebook](report/chapter17-gmm.Rmd), [functions](code/count_iv.R) and [edits](output/chapter17-gmm.patch). The GMM fits and eight-cell simulations extend R book `9068c14`.

## Chapter 18. Longitudinal g-methods

[Lean source](CausalEconometricsLean/GMethods.lean). Why do inverse weights give us the g-formula in equations 1–2? Pick a history of covariates and treatments. We write its observed probability as its probability under the regimen times the assignment probabilities. Divide out those probabilities and add over finitely many histories. If we stabilize we still have a constant numerator for a given regimen. In regimeWeighting we only need positivity for histories that can occur under the regimen. We have taken the causal interpretation of the regimen law as given. In our two-period simulation take two fixed regimens and put the same errors into both sets of structural equations. Subtract. In regimeContrast we get 1 for early treatment alone and 1.5 for always treating relative to never treating. Add a constant to everybody’s outcome and the difference in the normalized means stays the same. Multiply the outcomes by a constant and we multiply the difference by it too. See rescaledRegimeContrast. For always versus never I get 1.548 by g-computation. With marginal structural models I get 1.652 trimming and 1.560 without trimming. For longitudinal TMLE I get 1.5369 with a 95% interval from 1.4436 to 1.6302. Where did the 1.5106 go? This is the TMLE for always treating. We still have to subtract the estimated mean of −0.026342 for never treating. Theorem targetingScore derives the estimating equation for a coefficient in the weighted logistic update with fixed offsets. In the always-treated fit, the weighted mean residual was below 0.000000000005 in absolute value at both the outcome and intermediate covariate updates. This checks the fitted targeting steps. For two decisions at a fixed baseline with finitely many intermediate covariate values, longitudinalBias expresses the population bias as products of treatment-probability and outcome-regression errors. Theorem longitudinalDoubleRobust shows that the regimen mean is recovered when the combined population targeting residual vanishes within that baseline and either both outcome regressions or both treatment models are correct. The chapter’s sample fit targets marginal scores. Theorem marginalDoubleRobust proves the population result with a single targeting equation averaged over any baseline distribution, including continuous baselines. At each decision either the corresponding treatment probability or the corresponding outcome regression must be correct, and which model is correct may vary by history. Theorem kernelDoubleRobust extends the result to a continuous intermediate covariate with a baseline-dependent distribution under the chosen regimen. It assumes integrable outcome regressions and correctness almost everywhere under that distribution. The interval results below explain which additional conditions we need for sampling inference.

Theorem `naturalSecondDecision` checks the simulation’s contrast when only the first treatment is set and the second decision follows its usual logistic probability. At every fixed baseline and intermediate shock, early treatment raises the intermediate covariate by one. The conditional gain equals 1 plus half the increase in second-treatment probability. Integrating over the simulated normal covariate distribution gives an uptake increase of 0.16882 and an outcome gain of 1.08441. Holding the second treatment at zero instead gives 1.

The chapter fits separate main effects for the two treatment decisions. Theorem `additiveMSMContrast` checks what that restriction does to the always-versus-never contrast when all four histories have positive total weight. Let $m_{ab}$ and $w_{ab}$ denote each history’s weighted mean and total weight. The additive-model contrast minus the direct weighted difference $m_{11}-m_{00}$ equals the interaction $m_{11}-m_{10}-m_{01}+m_{00}$ times $(1/w_{00}-1/w_{11})/\sum_{ab}(1/w_{ab})$. A zero interaction or equal weight totals in the always and never groups gives equality. In the chapter’s uncapped R fit the additive contrast was 1.56004 and the direct difference was 1.55303. With capped weights they were 1.65247 and 1.64554.

For the weight cap in the marginal structural model example, `cappedHistoryMass` and `cappedMeanShift` show how capping changes a normalized mean within one regimen. Removing weight from histories with above-average outcomes lowers the mean. Removing weight from below-average histories raises it. For two equally common regimen histories with outcomes 1 and 0 and assignment probabilities 0.1 and 0.5, inverse weighting gives a mean of 0.5. Capping the weights at 4 gives 0.2857. This calculation isolates the change within one regimen. Theorem `reweightedContrast` accounts for the full change in the fitted regression. For each observation multiply its change in weight by its uncapped residual and its contribution to the contrast from the capped design. Summing these products reproduces the change exactly. Using the saved R fits, capping 50 weights raised the estimated always-versus-never contrast by 0.09243. The never-treated history contributed 0.04778, always-treated 0.04437, late treatment alone 0.00039 and early treatment alone −0.00011. These are signed contributions to the change in one fitted estimate.

Theorem `stabilizedSubgroupBalance` verifies the balance claim following the marginal structural model fit. Fix past treatment and choose any covariate subgroup with positive probability. With overlap and the true assignment probabilities, uncapped weights give that subgroup a treated fraction equal to the numerator treatment probability. The same fraction holds in every such subgroup. The result concerns the weighted population. Estimated weights in one sample can leave residual imbalance.

### How does sequential exchangeability identify the g-formula?

For Equation 1 fix a regime with $n$ decisions. Write $V$ for its potential outcome, $Y$ for the observed outcome and $S_t$ for taking the prescribed action at time $t$. Let $P_t$ be the observed law restricted to people who followed the regime before $t$. We need no normalization. Write $G_t$ for the history available before the action. The histories are nested. Set $G_n$ equal to the full information set.

Assume $V$ is integrable and agrees with $Y$ among those who followed all decisions. Put $\pi_t=E_{P_t}[1_{S_t}\mid G_t]$. We assume $\pi_t>0$ almost surely under $P_t$ and

$$
E_{P_t}[1_{S_t}V\mid G_t]=\pi_t E_{P_t}[V\mid G_t].
$$

This is the conditional mean restriction we use. [GFormulaExchange](oracle-clt/ProfileInference/GFormulaExchange.lean) derives it from conditional independence on a standard Borel space. Start with $Q_n=Y$ and work backward using the observed regressions

$$
Q_t=E_{P_{t+1}}[Q_{t+1}\mid G_t].
$$

[GFormulaStep](oracle-clt/ProfileInference/GFormulaStep.lean) shows why the change of population matters. If the next regression represents the conditional mean of $V$ under $P_{t+1}$, then $\pi_t Q_t=E_{P_t}[1_{S_t}V\mid G_t]$. We can cancel $\pi_t$. [GFormulaHistory](oracle-clt/ProfileInference/GFormulaHistory.lean) and [GFormulaRecursion](oracle-clt/ProfileInference/GFormulaRecursion.lean) prove by induction that $Q_t=E_{P_t}[V\mid G_t]$ almost surely, so $E[V]=E[Q_0]$. The result holds for every finite horizon. It requires no common positive lower bound on $\pi_t$.

[GFormulaSupport](oracle-clt/ProfileInference/GFormulaSupport.lean) gives a one-decision counterexample. Suppose a group known before treatment has positive probability and never receives the prescribed action. We can set $V$ to zero outside the group and any constant inside it. With zero outcomes on the treated arm, consistency and the conditional mean restriction hold for every such constant. The regime mean can be any real number.

### Which distribution do we integrate over?

Write $X=L_0$, $A=A_0$, $M=L_1$ and $B=A_1$. In the two-decision example, [GFormulaKernel](oracle-clt/ProfileInference/GFormulaKernel.lean) writes the identified mean as an integral against observed conditional distributions.

$$
\begin{aligned}
m(x,l)&=E[Y\mid X=x,A=a,M=l,B=b],\\
E[Y(a,b)]&=\int\!\!\int m(x,l)\,dP(l\mid x,A=a)\,dP(x).
\end{aligned}
$$

We estimate $m$ among those who took both prescribed actions. We average over $M$ among everyone who took the first prescribed action, including those who later chose differently. Finally we average over the original baselines. This distinguishes the three populations used in the formula.

### Why do the two regression sums differ?

The book draws independent standard normals $X,V,E$. In this example $V$ denotes the intermediate shock. Treatment uses fresh Bernoulli draws with $p(x)=\operatorname{logit}^{-1}(-0.5+0.8x)$.

$$
\begin{aligned}
P(A=1\mid X)&=p(X), & M&=X/2+A+V,\\
P(B=1\mid X,A,M)&=p(M), & Y&=(A+B+M+X)/2+E.
\end{aligned}
$$

We compare always treating with never treating. Setting both actions gives $Y(a,b)=a+b/2+3X/4+V/2+E$. The contrast is 1.5.

In the outcome regression on $1,X,A,B,M$, denote the last three slopes by $\alpha,\beta,d$. In the regression of $M$ on $1,X,A$, call the early slope $k$. The fitted g-formula gives $g=\alpha+\beta+dk$. Adding just the two outcome slopes drops $dk$.

Now let $\pi$ be the early slope in the regression of $B$ on $1,X,A$ and $\gamma$ the late slope in the regression of $M$ on $1,X,A,B$. [GFormulaProjection](oracle-clt/ProfileInference/GFormulaProjection.lean) derives the slopes when we omit $M$ from the outcome regression.

$$
\begin{aligned}
\alpha_s&=\alpha+dk-d\gamma\pi,\\
\beta_s&=\beta+d\gamma,\\
\alpha_s+\beta_s-g&=d\gamma(1-\pi).
\end{aligned}
$$

This identity holds for full-rank sample regressions and population projections. To determine the population sign, write $R$ for the residual of $A$ on $1,X$ and $S$ for the residual of $B$ on $1,X,A$. Independence and the assignment rules give

$$
E[SM]=E[V\{p(M)-p(X/2+A)\}]>0.
$$

The integrand is positive whenever $V\ne0$, so $\gamma>0$. Also $E[RB]=E[R\Delta]$ for $\Delta=p(M)-p(1/2+V)$. The logistic derivative bound gives $E[\Delta^2]\le0.04$, while $E[R^2]\ge E[p(X)(1-p(X))]\ge0.13$. Hence $2E[R\Delta]\le E[R^2]+0.04$ and $\pi<1$. The short regression sum exceeds 1.5 in the population. [GFormulaLogit](oracle-clt/ProfileInference/GFormulaLogit.lean), [GFormulaMoments](oracle-clt/ProfileInference/GFormulaMoments.lean) and [GFormulaBias](oracle-clt/ProfileInference/GFormulaBias.lean) prove the inequalities and their implications under the stated moment and projection conditions.

I used Gauss–Hermite quadrature for the two normal covariates and summed over all four treatment paths. For the sample column I kept seed 1 from the book. For the last column I drew 1,000 independent samples of 5,000 people each from the book equations and averaged the new estimates.

| Method | Population | Book sample | Replication mean |
|---|---:|---:|---:|
| Omit $M$, sum slopes | 1.79275 | 1.81303 | 1.79388 |
| Include $M$, sum slopes | 1.00000 | 1.04821 | 1.00020 |
| G-formula, exact substitution | 1.50000 | 1.54899 | 1.50103 |

In the original sample, omitting $M$ added 0.26404 to the fitted regime contrast. Including $M$ and summing only the treatment slopes removed 0.50077. The numerical population projections agreed within $10^{-10}$ at 80 and 120 quadrature nodes per normal.

### When is mean substitution exact?

Fix the baseline and both actions. If the outcome mean is affine in $M$, substituting its conditional mean is exact. An interaction $MB$ is linear in $M$ once we set $B=b$. A binary $M$ also permits exact substitution in an affine model. [GFormulaSubstitution](oracle-clt/ProfileInference/GFormulaSubstitution.lean) proves these identities. For a term $cM^2$, integration adds $c\operatorname{Var}(M\mid X,A)$ to the prediction at the mean. The correction cancels from a contrast if it is equal under the two regimes.

The book simulates 100 intermediate draws per person per regime. [GFormulaSimulation](oracle-clt/ProfileInference/GFormulaSimulation.lean) proves that for independent standardized draws the conditional simulation error has mean zero and variance $2d^2\hat\sigma_M^2/(100n)$. Its standard deviation was 0.000956. Simulation gave 1.548361 against 1.548986 by exact substitution. Reusing the same shocks across the two regimes cancels this error in the book’s additive model. The book already reuses the always-treated shocks for early only by resetting seed 99.

[Rendered calculations](output/chapter18-formula.md), [R notebook](report/chapter18-formula.Rmd), [functions](code/g_formula.R) and [edits](output/chapter18-formula.patch). We reproduced the data, fitted coefficients and simulated means from the three R caches at book commit `9068c14`.

### What does stabilization change?

For Equation 2 use the same restricted laws $P_t$ and assignment probabilities $\pi_t$ as in Equation 1. Along a prescribed history the numerator probabilities $c_t$ are positive constants. Write $W_t=\prod_{j<t}1/\pi_j$ and $C=\prod_{t<n}c_t$. Assume $W_t$ and $W_t V$ are integrable under $P_t$ at each step. [IPTWStep](oracle-clt/ProfileInference/IPTWStep.lean) proves

$$
\int W_{t+1}V\,dP_{t+1}=\int W_t V\,dP_t.
$$

We can take $W_t$ outside the conditional expectation because it uses only past information. The conditional mean restriction then cancels the current assignment probability. [IPTWPath](oracle-clt/ProfileInference/IPTWPath.lean) iterates the identity for the outcome and for the constant one. Consistency gives

$$
\frac{\int C W_nY\,dP_n}{\int C W_n\,dP_n}
=\frac{C E[V]}{C}=E[Q_0].
$$

At any finite horizon, normalized weighting recovers the same mean as the g-formula.

For $H$ mutually exclusive and exhaustive histories write $p_h$ for the probability of observing history $h$ and $U_h$ for its unstabilized weight, zero off that history. Assume overlap, $E[U_h]=1$ and finite second moments $v_h=E[U_h^2]$. Then $v_h\ge 1/p_h$. The stabilized numerator is $p_h$. [IPTWVariance](oracle-clt/ProfileInference/IPTWVariance.lean) proves

$$
\operatorname{Var}\left(\sum_h p_hU_h\right)
=\sum_h p_h^2v_h-1\le\sum_h v_h-H^2.
$$

The right side is the variance of the unstabilized weight. Its mean is $H$. The comparison can reverse if we divide it by $H$. Suppose 10% of people have treatment probability 0.01 and the rest have probability 0.9. Stabilization uses the marginal probability 0.811. Its weight variance is 6.560. Dividing the unstabilized weight by two gives variance 4.025. Neither calculation ranks standard errors for an outcome contrast.

### Why does the cap raise the contrast?

In the book simulation write $X=L_0$ and $V$ for the independent innovation in $L_1$. For a fixed history $h=(a,b)$, let $e_h$ be its probability given $X,V$ and $p_h=E[e_h]$. The intervention mean conditional on the shocks is $y_h=a+b/2+3X/4+V/2$. [IPTWCap](oracle-clt/ProfileInference/IPTWCap.lean) integrates out treatment assignment at cutoff $c>0$.

$$
e_h\min(p_h/e_h,c)=p_h R_h,\qquad
R_h=\min(1,c e_h/p_h).
$$

The capped mean is $E[R_h y_h]/E[R_h]$. Its departure from the regime mean depends on which shocks receive less weight.

For always treating take $(x,v)=(X,V)$. For never treating take $(x,v)=(-X,-V)$. The two pairs have the same distribution. Write $Z=3x/4+v/2$. The conditional means are $1.5+Z$ and $-Z$, respectively. In each case the retention factor $R(x,v)$ increases weakly in each coordinate. Independence and centering give

$$
\begin{aligned}
E[RZ]={}&\tfrac34 E[x\{R(x,v)-R(0,v)\}]\\
&+\tfrac12 E[v\{R(x,v)-R(x,0)\}]>0.
\end{aligned}
$$

We get two nonnegative products in [IPTWSelection](oracle-clt/ProfileInference/IPTWSelection.lean). For any finite positive cutoff we can make the logistic probability low enough to get a strictly positive product on an open set. With full support we then get a strictly positive integral in [IPTWTilt](oracle-clt/ProfileInference/IPTWTilt.lean). In [IPTWDirection](oracle-clt/ProfileInference/IPTWDirection.lean) we increase the always-treated mean and decrease the never-treated mean. This is why we get more than 1.5 for the unrestricted contrast.

The additive regression also uses histories 10 and 01. We calculated its target numerically. The population 99th percentile solves $\sum_h E[e_h\,1\{p_h/e_h>c\}]=0.01$. At $c=3.60727$, the capped means are $-0.03173$ for never and $1.56578$ for always. The unrestricted difference is 1.59750. The additive restriction subtracts 0.00279, giving 1.59471. In the original sample the same restriction added 0.00693.

### What if we estimate the cutoff?

Write $x_i$ for the true log weight, $\hat x_i$ for its fitted value and $P_n$ for the sample average. Suppose $P_n|\hat x_i-x_i|\to0$. For $a<b$,

$$
P_n 1\{x_i\le a\}\le P_n 1\{\hat x_i<b\}
+\frac{P_n|\hat x_i-x_i|}{b-a}.
$$

R can give us a cutoff between two observations in the sorted list. We still get the rank bounds in [IPTWRank](oracle-clt/ProfileInference/IPTWRank.lean). We can take logs and keep the same order. Suppose the frequencies for the true log weights converge to less than 0.99 to the left of the log cutoff and more than 0.99 to the right. Use the bound both ways and we get convergence of the fitted log cutoff in [IPTWQuantile](oracle-clt/ProfileInference/IPTWQuantile.lean).

For $z_i$ equal to a history indicator or that indicator times the outcome, assume $P_n|z_i|$ has a finite limit and $P_n|z_i|\,|\hat x_i-x_i|\to0$. [IPTWLogit](oracle-clt/ProfileInference/IPTWLogit.lean) bounds the latter average by the largest coefficient error times the sample average of $|z_i|$ times the sum of absolute regressors across the four logits. The same argument with $z_i=1$ gives the first bound. We assume coefficient consistency and finite limits for these regressor averages.

We first work out how far we can be off on each capped total per observation on account of the two errors. See [IPTWClip](oracle-clt/ProfileInference/IPTWClip.lean). Suppose somebody gives us convergence of the averages with true weights and the population cutoff. If the limiting masses are positive we can get the limits for the fitted cell means from [IPTWLimit](oracle-clt/ProfileInference/IPTWLimit.lean). Put those into the four-cell formula for the sum of slopes in [IPTWMSM](oracle-clt/ProfileInference/IPTWMSM.lean). We do all this along a given sequence. We haven’t shown that the logistic solver converges or that the bootstrap intervals have the stated coverage.

I wanted to see how much difference it made to estimate the probabilities again. I ran the chapter and resampled the 5,000 rows 999 times. If I keep the capped weights I get a bootstrap standard error of 0.0558. If I fit all the probabilities again and recalculate the cutoff I get 0.0482. Now draw 1,000 new samples of 5,000. I get 1.5959 on average for the capped additive estimate and 0.0496 for the standard deviation. How often did the nominal 95% intervals treating the weights as fixed cover? I get 97.8% for the capped target and only 66.4% for the causal contrast.

[Rendered calculations](output/chapter18-weights.md), [R notebook](report/chapter18-weights.Rmd), [functions](code/iptw_msm.R) and [edits](output/chapter18-weights.patch). We tested the patch separately against R book `9068c14`.

### How do we get the paired TMLE interval?

In the `ltmle` and `ltmle-contrast` chunks we set both treatments to $a$. Let $p_a$ be the probability of the first action and $g_a$ the product of both assignment probabilities along that history. Define $W_a=1\{A_0=a\}/p_a$ and $H_a=1\{A_0=A_1=a\}/g_a$. Write $Q_a$ for the targeted outcome prediction and $B_a$ for the targeted prediction one step earlier. We use the original outcome scale. The influence row is

$$
D_a=B_a-\bar B_a+W_a(Q_a-B_a)+H_a(Y-Q_a).
$$

For fitted rows we use the estimated denominators. The last two terms are the residuals from the two updates. Their averages were below $4\times10^{-11}$ in absolute value in both arms. The estimated contrast is $\bar B_1-\bar B_0$.

The package stacks the two regimens. It stores influence rows $(u,v)$ for the intercept and slope of a logistic model on the rescaled outcome. Let $R$ be the sample range of $Y$, $m_a$ the fitted mean on the unit scale and $d_a=m_a(1-m_a)$. [LTMLEInterval](oracle-clt/ProfileInference/LTMLEInterval.lean) solves the two information equations. We recover $D_0=R d_0u$ and $D_1=R d_1(u+v)$. The two calculations of the rows agreed within $4\times10^{-12}$.

The arm estimates are 1.510559 and $-0.026342$. We get 1.536901 with a 95% interval of $[1.443572,1.630230]$. The standard error is the sample standard deviation of $D_1-D_0$ divided by $\sqrt n$. The sample covariance of the two rows is 0.568855. Accounting for it gives 0.047618. Omitting it gives 0.049950.

### What is the efficiency bound in this simulation?

Let $X=L_0$, $V=L_1-X/2-A_0$ and $E=Y-(X+A_0+L_1+A_1)/2$. The three independent standard normals are recoverable from the observed record. [LTMLEHistory](oracle-clt/ProfileInference/LTMLEHistory.lean) constructs the four path probabilities given $X,V$. [LTMLERegime](oracle-clt/ProfileInference/LTMLERegime.lean) integrates the regressions under each regimen. With the true probabilities and regressions, the term $3X/4$ cancels. The centered contrast row reduces to

$$
D=(W_1-W_0)V/2+(H_1-H_0)E.
$$

The two increments are uncorrelated. [LTMLELoadings](oracle-clt/ProfileInference/LTMLELoadings.lean), [LTMLEVariance](oracle-clt/ProfileInference/LTMLEVariance.lean) and [LTMLEOracle](oracle-clt/ProfileInference/LTMLEOracle.lean) give

$$
\mathcal V=E[D^2]=\sum_{a=0}^1
\left\{\tfrac14 E[1/p_a]+E[1/g_a]\right\}=12.888645\ \text{(rounded)}.
$$

In $g_a$ we evaluate the second probability at $L_1=X/2+a+V$. Both decisions depend on $X$. [LTMLEGaussian](oracle-clt/ProfileInference/LTMLEGaussian.lean) and [LTMLEMoments](oracle-clt/ProfileInference/LTMLEMoments.lean) retain the cross term when multiplying the inverse logits. All moments needed for this variance are finite. At 5,000 observations the benchmark standard error is 0.050771.

To see why this is an information bound, tilt the observed law by $1+ts$ for a bounded measurable score $s$ with mean zero. For a history $F$, write $r_F=1+tE[s\mid F]$. [LTMLEProject](oracle-clt/ProfileInference/LTMLEProject.lean) integrates out the future one step at a time. [LTMLEBayes](oracle-clt/ProfileInference/LTMLEBayes.lean) verifies the correction factors for the inverse probabilities. With $A=A_0$, $M=L_1$ and $B=A_1$, they are

$$
K_0=\frac{r_X}{r_{X,A}},\qquad
K_1=K_0\frac{r_{X,A,M}}{r_{X,A,M,B}}.
$$

Under the new law the intervention contrast equals 1.5 plus the expectations of the two increments multiplied by $K_0$ and $K_1$, respectively. The residuals use the original structural equations to express the contrast. We allow the law of the residuals to change. [LTMLEIntervention](oracle-clt/ProfileInference/LTMLEIntervention.lean) checks the change of measure.

Under the original law each adjusted increment still has mean zero. The first multiplier depends only on $X,A$ and the second uses no final shock. [LTMLEResidual](oracle-clt/ProfileInference/LTMLEResidual.lean) proves this orthogonality. The multipliers are uniformly bounded near zero and converge to one. [LTMLERatio](oracle-clt/ProfileInference/LTMLERatio.lean) and [LTMLEDerivative](oracle-clt/ProfileInference/LTMLEDerivative.lean) pass the limit through the integrals. The derivative of the contrast is $E[sD]$.

For every such score with positive variance, the ratio $E[sD]^2/E[s^2]$ is at most $\mathcal V$. The row $D$ is unbounded. [LTMLETruncate](oracle-clt/ProfileInference/LTMLETruncate.lean) centers $D\,1\{|D|\le k\}$ and lets $k$ increase. [LTMLEInformation](oracle-clt/ProfileInference/LTMLEInformation.lean) proves that the supremum over these bounded density paths is exactly $\mathcal V$. This is the bound when the observed law can vary beyond the parametric simulation family.

### Does the default probability floor matter?

[LTMLEFit](oracle-clt/ProfileInference/LTMLEFit.lean) and [LTMLEInterval](oracle-clt/ProfileInference/LTMLEInterval.lean) give sufficient conditions for the fitted contrast to attain the bound. In each arm write $u=Q_a-B_a$, $v=Y-Q_a$ for the true residuals and $\Delta$ for fitted minus true values. Suppress the arm subscript. The two first-order errors are

$$
\Delta B+W\Delta u+H\Delta v,\qquad
\Delta W\,u+\Delta H\,v.
$$

Assume both have vanishing empirical mean square and averages of order $o_p(n^{-1/2})$. For each pair $(\Delta W,\Delta u)$ and $(\Delta H,\Delta v)$ require the product of empirical root mean squares to be $o_p(n^{-1/2})$. The combined targeting residual average must also be $o_p(n^{-1/2})$. Under these conditions, measurability and independent sampling, Lean proves consistency of the standard error scale, a standard normal studentized limit and nominal limiting coverage. The proof allows estimation and evaluation on the same rows.

The package bounds both cumulative probabilities below by 0.01. For any fixed floor $\delta>0$, consider people who took only the first treatment, with $V>2$ and $1/p_1>1/\delta+1$. The final weight vanishes. The error in the first weight exceeds one in magnitude, as does the true intermediate residual. [LTMLETail](oracle-clt/ProfileInference/LTMLETail.lean) proves this event has positive probability. [LTMLEFloor](oracle-clt/ProfileInference/LTMLEFloor.lean) applies the strong law. The empirical mean square of the second error above cannot tend to zero. The theorem therefore leaves the limiting coverage of this default fit open.

In the book sample we never needed the floor in the targeting step. We drew 1,000 samples of 5,000 the same way and saw a change in a targeting weight in 81 of them. With or without the default floor we covered 1.5 with our 95% intervals 94.2% of the time.

[Rendered calculations](output/chapter18-tmle.md), [R notebook](report/chapter18-tmle.Rmd), [functions](code/longitudinal_tmle.R) and [edits](output/chapter18-tmle.patch). We checked the independent solver against `ltmle` on the book sample and six draws where the floor affected targeting. We checked the estimates against R book `9068c14`.

## Chapter 19. Causal survival analysis

Theorem `survivalGainSlope` explains why a constant protective hazard ratio can give a changing absolute survival benefit. At a fixed covariate profile with treatment hazard ratio $r$, the survival difference increases until the untreated cumulative hazard reaches $-\log(r)/(1-r)$. In the chapter’s Weibull simulation this threshold is 1.2133. At age 60 and sex coded zero, the gain peaks at about 10.44 years and equals 14.62 percentage points. These figures describe the generating model at one profile.

[Lean source](CausalEconometricsLean/SurvivalEffects.lean). We want the mean number of years alive in the first five years. For somebody who lives seven years I count five. Or I can take the area under the survival curve up to year five as in equation 2. In restrictedMean we show we get the same population mean either way for any nonnegative horizon and nonnegative event time, discrete or continuous. We only need integrability after capping the time. I added up the Kaplan–Meier rectangles with the chapter function on the shared simulation CSV. Before adjustment I got 4.350798 and 4.147363 years, a difference of 0.203435 years. To get the population risk in horizonWeightedRisk divide the weighted number of events by the weighted number observed. We use finitely many histories, factor as assumed for treatment and censoring and require positive observation probabilities. The right censoring weights cancel. With treatment positivity the inverse treatment probabilities cancel too and we get the regimen risk. What if we cap them? Even if we got the models right we still have the treatment probability times the capped weight. We may be estimating a different risk. For the five-year risks I got 0.292 and 0.391 in R (difference −0.099). With no treatment cap I got −0.098795 for the difference. For a finite time grid within a covariate stratum, gridAugmentedRisk proves that the population augmented risk recovers the true event risk if, in each interval, either conditional event survival is correct or the combined treatment and censoring weight is correct. R reproduced the continuous-time five-year differences of −0.1060 by g-computation, −0.0952 by IPTW and −0.0988 by AIPTW (95% interval −0.1516 to −0.0460). For differentiable survival curves, smoothAugmentedRisk integrates the derivative of the true-to-working survival ratio. Within a covariate stratum, the augmented population risk equals the true risk if at every time either the working event hazard is correct or the observation-weight ratio is one. The result assumes positive working survival and an integrable correction. Theorems observedEventMoment and observedRiskSet derive the event and risk-set contributions from the joint law under conditional independent censoring. If an event at the censoring time counts as observed, the event contribution uses the probability of censoring at or after that time. Theorem pairedRiskVariance verifies the variance calculation for a contrast from paired, sample-scaled influence contributions. Using the 1,500 subject-level contributions stored in each R fit reproduces the reported standard errors of 0.01817125, 0.02676687 and 0.02693832 for g-computation, IPTW and AIPTW. Connecting the observed moments to the full fitted estimating equation and deriving the influence contributions themselves remain open.

The chapter counts an event at time t as observed when censoring occurs at exactly t. Under conditional independence, its observation probability is therefore the probability of censoring at or after t. Theorem `eventTieWeightGap` quantifies the consequence of using the post-jump survival instead. Within a stratum, suppose the event mass at t is e, the censoring mass there is a, and censoring strictly after t has probability g > 0. Using 1/g overstates the expected event contribution by e × a/g. This calculation concerns the weighted event total before Hájek normalization. The simulation CSV has one shared event and censoring time by year five: one event and one censoring record at 0.8994 years.

For the five-year Hájek risk in the IPCW example, `hajekRiskInfluence` derives the change in each arm’s normalized risk when a small fraction of the population is replaced by one observation. It is the subject’s combined weight divided by the arm’s average weight, times event status minus arm risk. In the chapter’s 1,500 records, numerical differentiation agreed with this expression for every subject in both arms. The treated-minus-control contributions have mean zero to rounding and give a fixed-weight standard error of 0.02739. This calculation holds the fitted treatment weights, weight cap and censoring predictions fixed. Theorem `refittedRiskDerivative` allows the full weights to change along a differentiable refitting path. Each weight derivative multiplies the subject’s event status minus the arm risk, and the sum is divided by the total weight. Applying the logistic score derivative to all 1,500 subjects gives a standard error of 0.02697 when the treatment propensity is refitted and the numerical cap and censoring predictions are fixed. Refitting the logistic model under 25 pairs of opposite subject-weight perturbations reproduced the analytic contrast derivatives with maximum absolute discrepancy below 0.000000001. Theorem `coxCensorWeightDerivative` splits the change in each nonzero censoring weight into changes in the fitted baseline cumulative hazard and linear predictor. As a numerical check on the full estimation procedure, we resampled the 1,500 subjects with replacement 1,000 times (R seed 1905). Each resample refit the propensity and censoring models and recomputed the pooled 99th-percentile cap. The original-sample weights matched those in the chapter to within 0.0000000001. All resamples returned finite estimates. The original five-year risk difference was −0.09873, the bootstrap standard error was 0.02767, and the central percentile interval was [−0.14953, −0.03975]. These are subject-bootstrap results for this dataset. Theorem `baselineHazardDerivative` differentiates the fitted baseline cumulative hazard through both the weighted censoring counts and their risk-set denominators. The sample has 154 distinct censoring times through year five. Summing the reciprocal risk-set totals reproduced the uncentered Cox baseline cumulative hazard of 0.15422. Using coefficient changes from 25 pairs of perturbed Cox fits, the formula reproduced the numerical baseline-hazard derivatives to within 0.000000002. For the 99th-percentile cap, `cappedWeightDerivative` shows that away from a tie, a capped subject’s weight follows changes in the cutoff, while a subject below the cap follows changes in the raw weight. The fitted cutoff was 4.86319. All 15 subjects above it were treated. Holding the fitted models fixed, the derivative of the five-year risk difference with respect to the numerical cutoff was −0.00035102 per unit, matching a centered finite difference. Theorem `fixedScoreQuantileInfluence` derives the percentile contribution with the propensity function held fixed. For a differentiable contamination path, a positive density at the cutoff, and a contaminating weight away from the cutoff, the derivative is the percentile level minus the below-cutoff indicator, divided by that density. In the chapter data, a Gaussian kernel with bandwidth 0.18937 gave density 0.02033 at the cap. Multiplying the percentile influence by the risk contrast’s cutoff derivative gave a component standard error of 0.0000444. Halving and doubling the bandwidth gave 0.0000452 and 0.0000382. Combining the empirical risk, fitted propensity, percentile, baseline hazard and Cox coefficient contributions for each subject gives a plug-in standard error of 0.02693. We estimated the effect of fitting the propensity on the percentile by kernel-averaging the raw-weight gradients near the cutoff. Summing within each subject before taking the sample variance retains the covariance among all five contributions. With the numerical cutoff fixed, the remaining four contributions matched 25 central finite differences from refitting both models to within 0.00000005. This calculation assumes a smooth positive raw-weight density at the population cutoff. It estimates sampling uncertainty for this dataset. Coverage of the resulting interval remains unproved. As a paired check, we refit both models after deleting each of the 1,500 subjects. Recomputing the percentile in every deletion gave a jackknife standard error of 0.0270201. Keeping the original cutoff gave 0.0270244. Theorem `jackknifeRiskVariance` verifies the equivalence of the centered delete-one and pseudovalue calculations. After applying the pre-jump event weights from book commit `e1e3c84`, we repeated all 1,500 deletions and all 1,000 bootstrap resamples. The corrected contrast was −0.09872502, the bootstrap standard error was 0.02766533, and the percentile limits were −0.14953163 and −0.03975124. The plug-in standard error was 0.02693346, and 25 central differences agreed with the fixed-cap derivative to within 4.25 × 10⁻⁸. All reported uncertainty measures agree with the earlier results at their displayed precision.

For the Cox interpretation, `mixtureHazard` derives the population hazard for finitely many baseline strata by differentiating their pooled survival curve. The weight on each stratum is its share among survivors at that time. Treatment can change those shares even with the same initial distribution of covariates in both arms. In the chapter’s Weibull model, the hazard ratio within every age and sex stratum is 0.6703. Integrating over its stated age and sex distribution in R gives population hazard ratios of 0.6718 at one year, 0.6831 at five years and 0.6999 at ten years. The reported Cox coefficient targets the conditional ratio.

A separate example shows how large this change in survivor composition can be. Suppose half the population has an exponential event rate of 1 and half has a rate of 101. Treatment halves each rate, so each group survives longer under treatment. At time $t=\log(16)/50$, the high-risk group makes up 1/257 of control survivors and 1/17 of treated survivors. Theorem `exponentialMixtureReversal` checks the resulting marginal hazards exactly. They are 357/257 under control and 117/34 under treatment. The treated arm has the higher hazard at this instant because more high-risk people have survived to enter its risk set.

Theorem `rmstHorizonDerivative` connects the two absolute treatment effects reported in the simulation. For continuous survival curves, the rate at which the restricted mean survival gain changes as we extend follow-up is the treated-minus-control survival probability at the cutoff. This equals the negative of the cumulative risk difference there. At five years the simulated population curves give a slope of 0.10837 years of survival gain per additional year of horizon. Integrating the curves gives gains of 0.27093 years at five years and 0.38661 years at six years. The full extra year contributes 0.11569 because the survival difference changes over that year.

For the adjusted RMST calculation, `weightedKaplanMeierUncensored` checks the weighted survival curve when everyone is followed through the horizon or until their event. At each distinct event time, we subtract the total weight of all tied events from the risk set. If positive weight survives through the horizon, the product of the survival factors equals the surviving fraction of baseline weight. With censoring, a withdrawal also changes the next risk set and the cancellation used here no longer follows.

### How do withdrawals change the risk set?

Let $Y=\min(T,C)$ and $\delta=1\{T\le C\}$. We observe an event when the two times agree. At each distinct observed time $u$ we start with the weight $r$ of everyone with $Y\ge u$. We count all events of weight $d$ before removing withdrawals of weight $k$. To compute both product limits we update

$$
\widehat S(u)=\widehat S(u^-)(1-d/r),\qquad
\widehat K(u)=\widehat K(u^-)\left(1-\frac{k}{r-d}\right).
$$

If nobody withdraws, we leave $\widehat K$ unchanged. If the last event exhausts the risk set, survival becomes zero. With initial mass $N$, [`simultaneous`](oracle-clt/ProfileInference/KMReverse.lean) proves two identities after every update.

$$
r-d-k=N\widehat S(u)\widehat K(u),\qquad
\widehat S(u)=1-\frac{1}{N}\sum_{v\le u}\frac{d_v}{\widehat K(v^-)}.
$$

Take the same arm weights in both products. With the first identity we can reconstruct the size of the next risk set. With the second we can calculate Kaplan–Meier by adding up weighted events. When we get to IPCW later in the chapter we fit a Cox curve for censoring and also change the normalization.

Suppose 10 people enter, two fail and three withdraw at the first time. One of the remaining five fails next. Kaplan–Meier gives $0.8(1-1/5)=0.64$. The censoring factor is $1-3/8=0.625$. The weighted event calculation gives $1-(2+1/0.625)/10=0.64$. Using $1-3/10$ instead gives $0.65714$. At a mixed tie with survivors, `swappedTie` shows that using $r$ in both factors overstates the fraction remaining by $dk/r^2$.

In the CSV the control withdrawal and event at 0.8994 years belong to different people. Replaying the generator gives times 0.89935696 and 0.89944293. Rounding hid their order. We used the recorded times to reproduce the analysis. Across all six curves the weighted event calculation recovered survival to within $5\times10^{-16}$, and the direct products matched `survfit` to within $2\times10^{-15}$.

### When does weighted Kaplan–Meier converge?

We use independent, identically distributed records and a nonnegative integrable weight $W$ with mean one. Multiplying every weight in an arm by the same positive constant leaves the curve unchanged. Under the weighted distribution suppose $T$ and $C$ are independent. Write $F(t)=P_W(T\le t)$ and $G_-(t)=P_W(C\ge t)$. We require $G_-(\tau)>0$.

[`arm`](oracle-clt/ProfileInference/KMTarget.lean) gives one causal application. Assume positive arm probabilities and exchangeability of assignment given baseline covariates for the pair of potential event time and censoring time. Assume the observed event time agrees with the potential time in that arm. Weighting by the arm indicator divided by its propensity recovers the joint law of the pair. If this pair is independent in the target population, the weighted risk and observed event contributions satisfy

$$
\begin{aligned}
E[W1\{Y\ge t\}]&=(1-F(t^-))G_-(t),\\
E\left[\frac{W\delta 1\{Y\le t\}}{G_-(Y)}\right]&=F(t),\quad 0\le t\le\tau.
\end{aligned}
$$

In the second line we set the contribution to zero outside the event set before dividing. [`observedLaw`](oracle-clt/ProfileInference/KMObserved.lean) also proves the strict inequality version. We need both at atoms.

Independence within strata alone can fail after pooling. Suppose half the population fails at 2 and half at 4. Half the first group withdraws at 1. Everyone else has censoring time 5. Event time is constant within each group, so censoring is independent there. At 2 we see one quarter of the population fail out of three quarters still at risk. Pooled Kaplan–Meier gives $2/3$ while population survival is $1/2$.

For the convergence proof divide the sample risk and event weights by sample size. Let $B$ equal one minus the cumulative observed event average weighted by $1/G_-$, and write $p=d/r$. At each jump [`update`](oracle-clt/ProfileInference/KMProduct.lean) gives

$$
(\widehat S-B)_{\rm new}
=(1-p)(\widehat S-B)_{\rm old}
+p\left(\frac{r}{G_-(u)}-B_{\rm old}\right).
$$

The coefficients are nonnegative and sum to one. This controls the gap even when the last risk set is small. Suppose the risk average misses its expectation by at most $\epsilon G_-(\tau)$ uniformly through $\tau$, and both cumulative event averages miss theirs by at most $\epsilon$. [`Rows.bound`](oracle-clt/ProfileInference/KMBound.lean) gives

$$
\sup_{0\le t\le\tau}|\widehat S(t)-(1-F(t))|\le 3\epsilon.
$$

[`uniformLaw`](oracle-clt/ProfileInference/KMUniform.lean) proves uniform convergence almost surely for nonnegative integrable marks by bracketing both sides of each jump. [`consistency`](oracle-clt/ProfileInference/KMConsistency.lean) transfers the result to nonnegative fitted weights when their sample mean absolute error tends to zero almost surely. We need no positive lower bound on event survival.

[`rectangle` and `rmst`](oracle-clt/ProfileInference/KMRectangles.lean) justify the integration in equations 2 and 3. On an interval with no recorded time strictly inside, its contribution is its width times the survival value after the left endpoint. Duplicate endpoints contribute zero. The integrated curve converges almost surely to the restricted mean, and subtracting the two arm means gives the gain.

### What happens at the administrative cutoff?

Under the event convention of equation 1 we have

$$
\{Y>t\}\cup\{Y=t,\delta=0\}=\{T>t,C\ge t\}.
$$

[`endpoint`](oracle-clt/ProfileInference/KMEndpoint.lean) divides the weighted probability on the left by $G_-(t)$ to recover survival. Independent exponential dropout with mean 40 and a 12-year cutoff gives $G_-(12)=e^{-0.3}$ while $P(C>12)=0$. All 253 administrative withdrawals in this sample were event-free through year 12. We checked their unrounded times. No one exited exactly at five, so including withdrawals at the horizon leaves the five-year result unchanged.

For any $t>12$, consider two populations with event times fixed at $t$ and $t+1$. The records agree under any common censoring law supported through year 12. Survival at $t$ is zero in the first and one in the second. Theorem `beyond` establishes this failure of identification.

### Which gain does the cap estimate?

We use the unrounded generator to separate population selection from sampling variation. Let $X=(\mathrm{age}-60)/10$ be standard normal and $B$ an independent fair binary variable. Treatment has probability $\operatorname{logit}^{-1}(-1+0.3X+0.4B)$. Under arm $a$, let $\eta_a=-0.4a+0.3X+0.3B$. [`generator`](oracle-clt/ProfileInference/KMWeibull.lean) verifies equation 4 from the inverse transformation of a uniform draw.

$$
S_a(t\mid X,B)=\exp\{-(0.11t)^{1.4}\exp(\eta_a)\}.
$$

Here $0.11$ is an inverse time scale. The baseline Weibull scale is $1/0.11$ years. Dropout and the administrative cutoff are independent of all other draws.

For arm probability $p_a$ and cap $c>0$, set $h_a=\min(1,cp_a)$. Since $p_a\min(1/p_a,c)=h_a$, the normalized curve is

$$
S_{a,c}(t)=\frac{E[h_a S_a(t\mid X,B)]}{E[h_a]}.
$$

At $c=1$ this is the crude comparison. Without a cap both fractions of mass retained equal one. Survival falls with both covariates. The retained fraction rises with both under treatment and falls with both under control. [`attenuated`](oracle-clt/ProfileInference/KMSelection.lean) and [`integrated`](oracle-clt/ProfileInference/KMGain.lean) prove that the capped survival difference and its integral are no greater than the corresponding population effects. The result allows any age distribution independent of the fair binary covariate.

| Five-year RMST gain in years | Population | Book sample | Mean over 1,000 samples |
|---|---:|---:|---:|
| Crude | 0.194634 | 0.203435 | 0.195161 |
| Pooled 99th percentile | 0.268907 | 0.275274 | 0.270120 |
| Uncapped | 0.270925 | 0.277569 | 0.272227 |

We computed the population column by numerical quadrature. The pooled population cutoff is 4.95430. Each fresh sample of 1,500 refits the propensity and percentile on unrounded data. Capping changed the paired gain by $-0.002108$ years on average with Monte Carlo standard error $0.000070$. The calculated population change is $-0.002018$ years.

The convergence argument assumes almost sure consistency of the logistic coefficients. With finite first moments, [`logit`](oracle-clt/ProfileInference/KMLogit.lean) then bounds the mean absolute log-weight error. If the true log-weight distribution crosses the requested percentile strictly, [`percentile`](oracle-clt/ProfileInference/KMPercentile.lean) proves convergence of fitted cutoffs satisfying the sample rank inequalities. [`capped`](oracle-clt/ProfileInference/KMCapped.lean) gives the required weight convergence. For [uncapped weights](oracle-clt/ProfileInference/KMUncapped.lean) a sufficient condition is integrability of $R\exp(MR)$, where $R$ sums the absolute regressors and $M$ exceeds the largest absolute coefficient by at least one. These are sufficient conditions. We have not proved convergence of the numerical logistic solver or confidence interval coverage for these curves.

[Replication](output/chapter19-km.md) · [R Markdown](report/chapter19-km.Rmd) · [R code](code/kaplan_meier.R) · [Chapter edits](output/chapter19-km.patch)

### Who fails next in the Cox model?

For the adjusted Cox regression in Chapter 19, let $x$ contain treatment, age minus 60 and sex. Equation 4 gives the conditional hazard

$$
h(t\mid x)=1.4(0.11t)^{0.4}\,0.11\exp(x^\top\beta),
\qquad \beta=(-0.4,0.03,0.3).
$$

[`survivalDeriv` and `bookRatio`](oracle-clt/ProfileInference/CoxWeibull.lean) differentiate the survival curve and verify that changing only treatment multiplies the hazard by $\exp(-0.4)$ at every positive time. At time zero both hazards vanish. The earlier mixture calculation explains why pooling over profiles can give a different ratio.

Take the people still at risk at $t$. Given their profiles, assume independent remaining lifetimes and no intervening withdrawals in the comparison. Put $q_i(u)=S_i(t+u)/S_i(t)$. The probability that only person $i$ fails over the next $u$ units of time is

$$
p_i(u)=(1-q_i(u))\prod_{j\ne i}q_j(u).
$$

[`oneRate` and `partialLaw`](oracle-clt/ProfileInference/CoxFailure.lean) show that $p_i(u)/u$ tends to the individual hazard. Conditional on exactly one failure and with a positive common baseline hazard, we obtain

$$
\lim_{u\downarrow0}\frac{p_i(u)}{\sum_j p_j(u)}
=\frac{\exp(x_i^\top\beta)}{\sum_j\exp(x_j^\top\beta)}.
$$

Center age at 60. We subtract the same amount from all the predictors. This cancels in the partial likelihood contribution for one failure. So we also have no way to estimate a separate intercept here.

### How does Efron handle tied failures?

At a time with $m$ failures let $R$ be the sum of $\exp(x_j^\top b)$ over those at risk and $F$ the sum over those failing. The contribution to the log partial likelihood is

$$
\sum_{i\ {\rm failing}}x_i^\top b
-\sum_{k=0}^{m-1}\log(R-kF/m).
$$

The fractional denominators approximate the removal of successive failures. A person withdrawing at this time contributes to $R$ alone. Breslow uses $R$ throughout. For a pair, [`pair`](oracle-clt/ProfileInference/CoxInformation.lean) shows that Efron increases the log likelihood at the same coefficients by $\log\{R/(R-F/2)\}$. The increase depends on the coefficients.

For each denominator, let $w_j$ denote the adjusted weight. Give each failing person a distinct fraction in the sum. For a direction $d$, set $v_j=x_j^\top d$ and $\bar v=\sum_j w_jv_j/\sum_j w_j$. The score contribution for failure $i$ and its negative derivative along $d$ are

$$
v_i-\bar v,\qquad
\frac{\sum_j w_j(v_j-\bar v)^2}{\sum_j w_j}.
$$

[`gradientAt`](oracle-clt/ProfileInference/CoxScore.lean) and [`infoAt`](oracle-clt/ProfileInference/CoxInformation.lean) prove these formulas after summation and division by sample size. [`flat`](oracle-clt/ProfileInference/CoxRisk.lean) shows exactly when a risk set contributes zero information in direction $d$. Every person with positive weight then has the same $v_j$.

### When do the fitted Cox coefficients converge?

Theorem [`consistent`](oracle-clt/ProfileInference/CoxConsistency.lean) permits a numerical solution and an unrestricted coefficient space. We take independent, identically distributed observations with $Y=\min(T,C)$ in $[0,\tau]$ and $\delta=1\{T\le C\}$. The following conditions suffice.

We require positive probability of reaching $\tau$ and no atoms in observed failure times. Withdrawals can have atoms. The covariates have finite first moments. Both $\exp(X^\top b)$ and $\|X\|_1\exp(X^\top b)$ are integrable at every fixed $b$. Each nonzero linear combination of covariates varies among those reaching $\tau$. This last condition is sufficient for identification and can be stronger than necessary.

Let $\nu$ denote the covariate law, $w(t,x)=P(Y\ge t\mid X=x)$ and $\Lambda$ a nonzero baseline hazard measure supported on the follow-up period. We require the observed failure law

$$
P(Y\in dt,\delta=1,X\in dx)
=w(t,x)\exp(x^\top\beta)\,\Lambda(dt)\,\nu(dx).
$$

Under independent censoring given covariates, $w$ is the product of the two probabilities of reaching $t$. [`hazardLaw`](oracle-clt/ProfileInference/CoxHazard.lean) derives the integrated failure identity from [the two observed densities](oracle-clt/ProfileInference/CoxDensity.lean). The proof takes these laws as assumptions. We check the Weibull derivative separately.

Write $A_b(t)=E[1\{Y\ge t\}\exp(X^\top b)]$. Replacing risk sums by averages adds a constant independent of $b$. The limit per subject is

$$
L(b)=E[\delta\{X^\top b-\log A_b(Y)\}].
$$

[`gap`](oracle-clt/ProfileInference/CoxGap.lean) applies $\exp(u)\ge 1+u$ to the predictor change less the log risk ratio. Variation among those followed through $\tau$ makes the inequality strict for every wrong coefficient. Integrating over failure times gives [`identify`](oracle-clt/ProfileInference/CoxIdentify.lean), so $L(b)<L(\beta)$ for $b\ne\beta$.

At any fixed $b$, [`uniform`](oracle-clt/ProfileInference/CoxUniform.lean) controls every risk denominator at once. The weight of failures at a single time is the difference of two cumulative sums, one including that time and one excluding it. Both converge uniformly to the same limit when failures have no atoms. Efron's fractional correction therefore vanishes on the scale of risk averages.

[`pointwise` and `neighborhood`](oracle-clt/ProfileInference/CoxPointwise.lean) give convergence of the objective and an upper bound on how much it can rise near each point. A [finite cover](oracle-clt/ProfileInference/CoxCover.lean) makes the likelihood drop simultaneous on a sphere about $\beta$. [`exclude`](oracle-clt/ProfileInference/CoxSegment.lean) uses concavity to rule out solutions outside that sphere. If the sum of absolute score components divided by sample size tends to zero almost surely, the fitted coefficients and exponentiated coefficients converge almost surely.

### How well did the Cox interval cover?

We reproduced the generator and the cached Cox regression. The 1,500 records have 1,010 failures. The four pairs at 2.1546, 3.7735, 5.0481 and 6.9990 years all came from rounding. A separate Newton solver used four updates. Its adjusted treatment log hazard ratio was $-0.401414$ with standard error $0.071573$. Exponentiating the estimate and Wald limits gives 0.669373 and an interval of 0.581762 to 0.770177. The unrounded data give 0.669368. Breslow on the recorded data gives 0.669366.

To check coverage we repeated the design above with normal age, independent binary sex, logistic treatment assignment, Weibull failure times and independent dropout capped at 12 years. Each sample has 1,500 people. We kept the four-decimal rounding and used the treatment coefficient $-0.4$ as the reference. The first 1,000 intervals covered less often than expected. We checked every fit against the package solver and then added 9,000 new samples. Both solvers agreed on all initial coverage decisions.

| Samples | SD of estimate | Mean standard error | Coverage | Monte Carlo SE |
|---|---:|---:|---:|---:|
| First 1,000 | 0.07468 | 0.07104 | 0.9270 | 0.00823 |
| Additional 9,000 | 0.07023 | 0.07101 | 0.9529 | 0.00223 |
| All 10,000 | 0.07069 | 0.07101 | 0.9503 | 0.00217 |

We rounded everybody’s exit time. Does the consistency proof above apply? It uses diffuse failures. With a fixed rounding grid we can now have an atom at a failure time. We have numerical results on coverage for these rounded data. We don’t know the large sample distribution of the estimate here.

[Replication](output/chapter19-cox.md) · [R Markdown](report/chapter19-cox.Rmd) · [R code](code/cox_partial.R) · [Cox edits](output/chapter19-cox.patch)

### When does the Cox interval cover?

We return to unrounded age and follow-up. The target is the conditional treatment hazard ratio at fixed age and sex. Theorem [`observedWald`](oracle-clt/ProfileInference/CoxObserved.lean) proves the large-sample coverage of the inverse information interval under the conditions below. [`densityWald`](oracle-clt/ProfileInference/CoxObserved.lean) gives the same conclusion starting with the two observed densities. Both theorems derive the centering of the ordered scores.

Use the sampling, failure and identification conditions for [coefficient consistency](#when-do-the-fitted-cox-coefficients-converge). Let $U_n$ be the total score and $H_n$ the negative Hessian divided by $n$. We use the full risk set at each failure. We require a measurable fit satisfying

$$
U_n(\hat\beta)/\sqrt n\longrightarrow 0
\quad\text{almost surely}.
$$

This is stronger than the accuracy condition for consistency. It allows numerical error smaller than the sampling fluctuation of the score. [`solution`](oracle-clt/ProfileInference/CoxFitted.lean) derives consistency and measurability of the fitted information. The proof assumes the stated accuracy of the solver.

### Why do the two information calculations agree?

For a function $f$ of the covariates define its population risk mean at the true coefficient by

$$
m_f(t)=\frac{E[1\{Y\ge t\}\exp(X^\top\beta) f(X)]}{A_\beta(t)}.
$$

Write $m=m_X$, and let $\bar X_b$ denote the corresponding sample mean at $b$. The score from person $i$ is $R_i=\delta_i\{X_i-\bar X_\beta(Y_i)\}$. Put

$$
H=E\!\left[\delta\{m_{XX^\top}(Y)-m(Y)m(Y)^\top\}\right].
$$

The entries of $H$ average the risk set covariances over observed failures, with zero contributions from censored observations. Two calculations give this same limit almost surely.

$$
H_n(b_n)\longrightarrow H\quad (b_n\to\beta),
\qquad
\frac1n\sum_{i=1}^n R_iR_i^\top\longrightarrow H.
$$

For the first limit we need uniform control over failure times and a coefficient that can change with the sample. [`rows`](oracle-clt/ProfileInference/CoxTail.lean) handles signed covariates by differences of nonnegative weighted sums. [`moving`](oracle-clt/ProfileInference/CoxMoving.lean) bounds the change in these sums as coefficients move. The [exponential moment argument](oracle-clt/ProfileInference/CoxExponential.lean) uses the finitely many sign choices for the coordinates to dominate the required products. The positive mass still under observation at $\tau$ keeps the population denominators away from zero. [`stable`](oracle-clt/ProfileInference/CoxStable.lean) gives the first limit simultaneously for all convergent coefficient sequences on one event of probability one.

For the second limit, the [integrated failure identity](oracle-clt/ProfileInference/CoxBalance.lean) gives

$$
E[\delta X_j m_k(Y)]=E[\delta m_j(Y)m_k(Y)],
\qquad
E[\delta X_j X_k]=E[\delta m_{X_jX_k}(Y)].
$$

We expand the product of the two score components. The two mixed terms have the same expectation as the product of the population risk means. One copy cancels. [`entrySquare`](oracle-clt/ProfileInference/CoxStable.lean) controls replacement of the sample means even for unbounded age. [`agreement`](oracle-clt/ProfileInference/CoxAgreement.lean) gives the second limit in every fixed direction.

### How do changes in the risk set affect inference?

Every time we have a failure we lose somebody from the risk set. We put all exits in time order using row number for ties. We count zero for a withdrawal. We can have quite a few people leave the study at the administrative cutoff. But with independent draws and diffuse observed failures [almost surely no failure ties another exit](oracle-clt/ProfileInference/CoxUntied.lean).

For a fixed direction $d$, let $Z_{nk}$ be the projected score $d^\top R_i/\sqrt n$ at exit $k$, counting from zero. The [history](oracle-clt/ProfileInference/CoxExit.lean) contains the covariates and the scores at earlier exits. We prove that for every bounded measurable function $g$ of this history,

$$
E[g(\mathcal H_k)Z_{nk}]=0.
$$

The proof uses the [observed failure law](oracle-clt/ProfileInference/CoxIdentify.lean). To see why it applies, consider subject $i$ as a possible failure at $t$. Keep earlier records as observed. For everyone still at risk retain the covariates, replace the exit time by $t$ and hide the event indicator. We can still compute the number of exits strictly before $t$, their scores and the risk mean at $t$. [`visible`](oracle-clt/ProfileInference/CoxVisible.lean) proves that this replacement leaves the required integrand unchanged.

By [independence](oracle-clt/ProfileInference/CoxRefresh.lean) we may draw subject $i$ afresh while holding the other records fixed. [`compensate`](oracle-clt/ProfileInference/CoxCompensate.lean) applies the failure identity to that draw. Write $A_i(t)=1\{Y_i\ge t\}\exp(X_i^\top\beta)$ and let $N_{<}(t)$ count earlier exits. After summing over possible failures, the integrand contains the factor

$$
\sum_i A_i(t)\,d^\top\{X_i-\bar X_\beta(t)\}=0.
$$

At times with $N_{<}(t)=k$ each term has the same multiplier $g(\mathcal H_k)/\sqrt n$. Elsewhere the multiplier is zero. The [weighted sum cancels](oracle-clt/ProfileInference/CoxCancel.lean) by the definition of the risk mean, including when nobody remains. [`paidZero`](oracle-clt/ProfileInference/CoxPayments.lean) integrates the identity. The [history argument](oracle-clt/ProfileInference/CoxHistory.lean) extends it to complex tests for the characteristic function.

The largest score also has a bound known from the covariates alone. The risk mean is a weighted average, so

$$
\max_k |Z_{nk}|\le B_n
=\frac{2}{\sqrt n}\left(\sum_{i=1}^n |d^\top X_i|^4\right)^{1/4}
\longrightarrow 0\quad\text{almost surely}.
$$

The exponential moments imply a finite fourth moment. Apply the strong law to its sample average. [`sequentialLaw`](oracle-clt/ProfileInference/CoxOrdered.lean) combines this [bound](oracle-clt/ProfileInference/CoxMaximum.lean) with the centering result. The observed risk and failure laws suffice for this step. Deriving those laws from the chapter's latent Weibull and dropout draws is a separate question.

The sum of squared terms converges to $v=d^\top H d$. To prove the [normal limit](oracle-clt/ProfileInference/CoxCLT.lean), fix a frequency $u$ and put $x_i=uZ_{ni}$. We use the product

$$
\prod_i(1+\mathrm{i}x_i),
\qquad \mathrm{i}^2=-1.
$$

We skip the product when $|u|B_n>1$ and stop multiplying once the running sum of squares exceeds a fixed $K>u^2v$. The stopped product is bounded and has [expectation one](oracle-clt/ProfileInference/CoxCapital.lean) by sequential centering. Eventually neither restriction binds almost surely. The [approximation error](oracle-clt/ProfileInference/CoxProduct.lean) satisfies

$$
\left|\exp\!\left(\mathrm{i}\sum_i x_i\right)
-\exp\!\left(-\tfrac12\sum_i x_i^2\right)\prod_i(1+\mathrm{i}x_i)\right|
\le 4|u|B_n\sum_i x_i^2.
$$

The bound tends to zero. Dominated convergence gives the normal characteristic function $\exp(-u^2v/2)$.

### From the score to the hazard ratio

Assume $H$ is nonsingular and $V_j=(H^{-1})_{jj}>0$. The [mean value argument](oracle-clt/ProfileInference/CoxSecant.lean) uses a separate intermediate point for each score equation. Each point converges to $\beta$. The corresponding rows together converge to $H$. [Controlling the remainder](oracle-clt/ProfileInference/CoxInverse.lean) gives

$$
\sqrt n(\hat\beta_j-\beta_j)
=\left[H^{-1}\frac{U_n(\beta)}{\sqrt n}\right]_j+o_p(1)
\ \Longrightarrow\ N(0,V_j).
$$

For the treatment coefficient we use the treatment row of the full inverse matrix. This accounts for estimating the age and sex coefficients. With $s_j^2=[H_n(\hat\beta)^{-1}]_{jj}/n$, the [studentized statistic](oracle-clt/ProfileInference/CoxWald.lean) tends to a standard normal variable. Exponentiation preserves coverage. For $z\ge0$ the limiting probability that the interval contains the hazard ratio is $\Phi(z)-\Phi(-z)$.

We checked the unrounded Weibull design with normal age, binary sex, logistic treatment assignment and independent dropout capped at 12 years. We measured age in decades from 60. Numerical integration gives $V_A=7.529083$, hence a treatment standard error of 0.07085 at $n=1500$. We drew 1,000 independent samples at each size. The two matrix errors are root mean squared Frobenius distances to $H$.

| Subjects | Score product error | Fitted information error | 95% coverage | Monte Carlo SE |
|---:|---:|---:|---:|---:|
| 500 | 0.06662 | 0.06906 | 0.944 | 0.00727 |
| 1,500 | 0.03701 | 0.03990 | 0.941 | 0.00745 |
| 6,000 | 0.01908 | 0.01972 | 0.941 | 0.00745 |

The two matrix errors got smaller. I got less than 95% coverage for all three sample sizes. In each case I was within two Monte Carlo standard errors of 95%. I used different draws for the earlier check with rounding.

[Information calculations](output/chapter19-information.md) · [R Markdown](report/chapter19-information.Rmd) · [R code](code/cox_information.R)

## Chapter 20. Mediation

### What does the linear path sum establish?

In equations 1–2 the treatment coefficient is $a$, the mediator coefficient is $b$ and the treatment-to-mediator coefficient is $c$. The [linear proofs](CausalEconometricsLean/Mediation.lean) distinguish a regression identity from identification of the paths. The opening graph in R book `9068c14` omits the direct arrow from treatment to outcome. The [correction](output/chapter20-mediation.patch) adds it.

In the classical mediation example, `fittedPathSum` proves an exact sample identity. Fit both linear regressions on the same observations with intercepts and nonzero treatment variation. The treatment coefficient in the outcome-only-on-treatment regression equals the fitted direct path plus the product of the two fitted mediator paths. With the chapter’s seed, R gives a direct path of 0.285582 and an indirect path of 0.357160. Their sum and the separate treatment regression both give 0.642742. This agreement follows from the regression equations even when the mediator is confounded. A causal interpretation still requires the assumptions in the chapter.

Theorem `observationalPathEquivalence` shows why fitting the classical mediation model cannot verify the causal split. In the chapter’s model the direct and indirect effects are 0.30 and 0.35. Raise the mediator coefficient from 0.7 to 1.1, lower the direct coefficient to 0.10, and subtract 0.4 times the mediator disturbance from the outcome disturbance. The alternative model gives exactly the same mediator and outcome for every person, while its indirect effect is 0.55. Both total effects are 0.65. The proportion mediated is therefore 53.8% in the original model and 84.6% in the alternative. The original simulation assumes independent disturbances. Allowing the alternative correlation leaves the two models observationally indistinguishable. Recreating the 10,000 observations using the chapter’s seed gave a maximum outcome difference below $2\times 10^{-15}$.

### Identifying a controlled direct effect

For equations 3–12 write $X$ for baseline covariates, $A$ for treatment and $M$ for the mediator. Fix levels $a,m$. Put $S=\{A=a,M=m\}$ and $V=Y(a,m)$. The regression and cell probability are

$$
Q(X)=E[Y\mid S,X],\qquad
p(X)=P(A=a\mid X)P(M=m\mid A=a,X).
$$

We allow continuous baseline covariates. The observed and potential outcomes are integrable and agree on $S$. Treatment is exchangeable for $V$ given $X$. Within arm $a$, the mediator is exchangeable for $V$ given $X$. Both assigned levels have positive conditional probability, the second within the selected arm. [`assignment`](oracle-clt/ProfileInference/MediationConditions.lean) derives the needed mean restrictions from conditional independence on standard Borel spaces.

[`identify`](oracle-clt/ProfileInference/MediationCell.lean) first removes selection on the mediator under the law restricted to the treatment arm, then removes treatment selection. This yields $Q(X)=E[V\mid X]$. The same file proves $E[1_S\mid X]=p(X)$ and $E[1_SY\mid X]=p(X)Q(X)$. In [`positive`](oracle-clt/ProfileInference/MediationAugment.lean), treatment overlap extends positivity of the mediator probability to the baseline population. Therefore

$$
E[V]=E[Q(X)]=E[1_SY/p(X)].
$$

We require the displayed weighted row to be integrable. Subtract the two treatment means at the same mediator level to obtain [equations 8–10](oracle-clt/ProfileInference/MediationControlled.lean). The earlier [`controlledCellIPW`](CausalEconometricsLean/Mediation.lean) gives the calculation within one finite stratum. A fixed continuous mediator level typically has zero probability. Dividing its indicator by a density leaves zero almost surely.

### When does augmentation correct a wrong model?

For working regression $q$ and inverse cell weight $w$, define $D=q(X)+w(X)1_S\{Y-q(X)\}$. With integrable terms, [`drift`](oracle-clt/ProfileInference/MediationAugment.lean) gives the exact conditional error in equations 11–12.

$$
E[D-V\mid X]=\{1-w(X)p(X)\}\{q(X)-Q(X)\}.
$$

We can get zero error by getting either factor right. For assignment we need the product of two probabilities. Get just the treatment probability right and we still have the mediator probability in the first factor.

The [fitted theorems](oracle-clt/ProfileInference/MediationFitted.lean) address a separate question. We use independent, identically distributed records and bounded outcomes in $[0,1]$. We allow the logistic regressions to use the same people whose fitted contributions we average.

We assume integrable design columns, a finite population score root, integrable score rows and a design for which every other coefficient changes the linear predictor with positive probability. [`scoreZero`](oracle-clt/ProfileInference/MediationConditions.lean) derives the population score equation from a correct conditional mean. An incorrect model may also have a finite score root. We require the fitted score per subject to tend to zero almost surely.

To see why the coefficients converge, let $b$ be the population root, $c$ a candidate and $L$ the logistic link. With design vector $x$, consider

$$
\{L(x^\top c)-L(x^\top b)\}x^\top(c-b).
$$

The expression is nonnegative and [its expectation is strictly positive](oracle-clt/ProfileInference/MediationLogit.lean) for $c\ne b$. A finite cover gives a lower bound on a sphere around $b$. The [score comparison along each ray](oracle-clt/ProfileInference/MediationRay.lean) excludes all sufficiently accurate fits outside that sphere. [`consistent`](oracle-clt/ProfileInference/MediationRoot.lean) allows unbounded parameter spaces. We assume the score tolerance is achieved. The proof does not establish numerical convergence of R's fitting algorithm.

We can then substitute fitted coefficients in the sample average. [`osc`](oracle-clt/ProfileInference/MediationOscillation.lean) bounds the change in one row over a shrinking neighborhood using a countable dense set. Its expectation tends to zero by dominated convergence. The [strong law for moving parameters](oracle-clt/ProfileInference/MediationMoving.lean) holds on one event for all coefficient sequences approaching the limit. Thus estimation and averaging may share data.

For IPW and AIPW we require an integrable bound on nearby inverse weights. In the chapter's two assignment regressions, the absolute column sum is at most $2+|W_1|+|W_2|$. [`finiteWeights`](oracle-clt/ProfileInference/MediationOverlap.lean) derives the bound from normal exponential moments. No fixed lower bound on assignment probabilities is needed. G-computation is consistent with a correct outcome limit, IPW with a correct joint probability limit, and AIPW under the product condition above. We apply these results to both arms.

### Why did the three estimates agree?

We repeated the chapter's binary experiment. For each of 5,000 people we draw independent standard normal $W_1,W_2$. The treatment, mediator and outcome are successive Bernoulli draws with probabilities

$$
\begin{aligned}
P(A=1\mid W)&=L(-1+W_1/2),\\
p_a(W)=P(M=1\mid a,W)&=L(-2+a/2+W_2/3),\\
Q_{am}(W)&=L(-1+a-m/2+(W_1+W_2)/3).
\end{aligned}
$$

Fix the mediator at zero. I want to see where the bias in estimating this effect comes from. I keep the treatment fit. I try predicting the outcome for everybody with the overall average, predicting the probability of mediator zero with the overall fraction at zero and then doing both. This lets us look at the two factors separately. We have the sample from the original seed and 400 more.

| Estimator | Population limit | Seed 1234 | Mean | SD |
|---|---:|---:|---:|---:|
| G-computation | 0.22167 | 0.25155 | 0.22272 | 0.01583 |
| IPW | 0.22167 | 0.25531 | 0.22264 | 0.01734 |
| AIPW | 0.22167 | 0.25543 | 0.22258 | 0.01733 |
| AIPW, pooled outcome | 0.22167 | 0.25527 | 0.22263 | 0.01732 |
| AIPW, pooled mediator | 0.22167 | 0.25667 | 0.22269 | 0.01718 |
| AIPW, both pooled | 0.21154 | 0.24401 | 0.21254 | 0.01675 |

IPW and AIPW had correlation 0.9933 across samples. The three original estimates moved together. The original g-computation estimate was 1.89 simulation standard deviations above the population effect. Pooling both models shifted the AIPW estimate by $-0.01004$ on average, with paired Monte Carlo standard error 0.00013. Integrating the bias formula gives $-0.01013$.

### Why is the effect smaller at mediator one?

Write $u=(W_1+W_2)/3$ and $r(u)=L(u)-L(u-1)$. The conditional effects at mediator zero and one are $r(u)$ and $r(u-1/2)$. Their difference is positive below $3/4$ and negative above it. [`reflected`](oracle-clt/ProfileInference/MediationLink.lean) shows that the differences at $u$ and $3/2-u$ have opposite signs and equal magnitudes.

The lower value in each pair lies closer to zero. Its [normal density is higher](oracle-clt/ProfileInference/MediationAverage.lean). [`controlledOrder`](oracle-clt/ProfileInference/MediationDGP.lean) derives the variance $2/9$ from the two independent normal covariates and proves the strict population ordering. Numerical integration gives 0.221665 and 0.190871.

### What identifies the natural effects?

Equation 13 splits the total by adding and subtracting a nested mean. The cross-world assumption in equation 14 is needed to replace the joint behavior of a potential outcome and another potential mediator by their marginal regressions. For a finite mediator write $\mu_{ac}=E[Y(a,M(c))]$. We obtain

$$
\mu_{ac}=E\!\left[\sum_m Q_{am}(X)P(M=m\mid A=c,X)\right].
$$

[`Source.identify`](oracle-clt/ProfileInference/MediationNatural.lean) uses mediator consistency, treatment exchangeability for the mediator and treatment overlap. [`Source.nested`](oracle-clt/ProfileInference/MediationNatural.lean) combines this with the controlled outcome result and cross-world mean independence for each category. [`natural`](oracle-clt/ProfileInference/MediationNested.lean) proves almost sure convergence for the fitted logistic predictions under the score conditions above and correct limiting regressions. This includes prediction designs with interactions. The original [`nestedMean` and `interactingPaths`](CausalEconometricsLean/Mediation.lean) cover finite stratum averaging and the linear interaction model.

What fails without the cross-world restriction? The [eight-record example](oracle-clt/ProfileInference/MediationWitness.lean) takes $A,M(0),M(1)$ as independent fair bits. Set $Y(0,m)=0$. In the first model, $Y(1,m)$ indicates $m=M(0)$. In the second, it indicates $m\ne M(0)$. Lean checks the observed cell counts, positivity, treatment randomization and within-arm mediator exchangeability in both models. The entire observed distribution agrees. Both total effects are $1/2$. The natural direct effects are 1 and 0, so the indirect effects are $-1/2$ and $1/2$.

### Does the order matter?

For a binary mediator, changing treatment second instead of first changes the direct effect by

$$
E[(p_1-p_0)\{(Q_{11}-Q_{10})-(Q_{01}-Q_{00})\}].
$$

[`orders`](oracle-clt/ProfileInference/MediationWitness.lean) proves this identity within a baseline stratum. The indirect effect changes by the opposite amount. A logistic model without a product in its linear predictor can still have an interaction on the probability scale.

| Order | Direct | Indirect | Total |
|---|---:|---:|---:|
| Population, treatment first | 0.218233 | −0.007516 | 0.210717 |
| Population, mediator first | 0.216408 | −0.005691 | 0.210717 |
| Sample, treatment first | 0.247454 | −0.009760 | 0.237693 |
| Sample, mediator first | 0.244728 | −0.007034 | 0.237693 |

In the binary design, treatment raises the mediator probability and the mediator decreases the treated outcome probability in every stratum. [`indirectNegative`](oracle-clt/ProfileInference/MediationDGP.lean) proves the strict sign of the average in the earlier [`binaryIndirect` calculation](CausalEconometricsLean/Mediation.lean). Quadrature gives $\mu_{10}=0.485459$, which rounds to 0.485. The book prints 0.486.

[Replication](output/chapter20-mediation.md) · [R Markdown](report/chapter20-mediation.Rmd) · [R code](code/mediation.R) · [Edits](output/chapter20-mediation.patch)

### What changes when treatment affects a confounder?

For equations 15–16, let $Z$ be measured after treatment and before the mediator. It may affect both the mediator and outcome. To evaluate $Y(a,m)$, we first adjust for $X,Z$ within treatment arm $a$. Then we average over the distribution of $Z$ in that arm. To draw the mediator, we use its distribution given $X$ in arm $c$. The draw is independent of the potential responses given $X$.

Write $b(z,m)=E[Y\mid X,A=a,Z=z,M=m]$, $q(z)=P(Z=z\mid X,A=a)$ and $t(m)=P(M=m\mid X,A=c)$. These functions depend on $X$. Within a baseline stratum the product mean is

$$
B(q,t,b)=\sum_{z,m}q(z)t(m)b(z,m).
$$

The population mean $G_{ac}=E[B(q,t,b)]$ gives the two effects.

$$
IDE=G_{10}-G_{00},\qquad IIE=G_{11}-G_{10}.
$$

[`Draw.formula`](oracle-clt/ProfileInference/MediationDraw.lean) proves identification for a finite mediator. It allows general baseline and intermediate histories, replacing the inner sum over $Z$ by conditional expectation. We assume consistency, integrability, positive treatment and mediator probabilities, treatment exchangeability given $X$ for the controlled responses and source mediator, and mediator exchangeability given $X,Z$ in the outcome arm. We require the randomized draw to have the source law and to satisfy conditional mean independence. We impose no such condition on the person's own potential mediator in the other arm.

For a binary mediator, [`mediatorDependence`](CausalEconometricsLean/Mediation.lean) compares using each person's binary mediator with drawing independently from the same distribution. Within a finite baseline stratum and treatment arm, the difference is the covariance of the natural mediator with the person's outcome change from switching the mediator from zero to one. The gap between the natural and interventional totals is the difference between the two arms' average covariances. A treatment-induced confounder can generate these terms. The two terms can also agree.

Equation 16 also admits a finite-category version of the binary mediator calculation. Within one treatment arm and baseline stratum, compare keeping each person’s own mediator with independently drawing a mediator from the same distribution. Theorem `categoricalMediatorGap` gives the difference in mean outcomes. For each category, subtract its probability from its membership indicator, multiply by the person’s potential outcome in that category and average. Summing these terms gives the gap. Thus preserving the proportions in all mediator categories can still change the mean outcome.

For the `medoutcon` simulation, [`binaryConfounderGap`](CausalEconometricsLean/Mediation.lean) gives the within-arm, within-baseline difference. It equals the variance of the binary confounder times its effect on mediator probability times the change in the mediator's outcome effect across confounder values. Enumerating the law gives an interventional direct effect of −0.07399 and indirect effect of −0.02459. Their sum is −0.09858 and the ordinary total effect is −0.08339. The seeded R fit gave direct estimates of −0.0708 by one-step estimation and −0.0679 by TMLE. Their 95% intervals both include zero.

### How does one observation affect the estimate?

In the finite example write $j(z,m)$ for the actual joint probability of $Z,M$ in arm $a$ given $X$. The weight $w(z,m)=q(z)t(m)/j(z,m)$ converts that joint law into the product law. We assume positive cell probabilities here. [`reverseRatio`](oracle-clt/ProfileInference/MediationTransport.lean) obtains the same weight from the regressions of treatment on $X,M$ and of $Z$ on $X,A,M$ used in `medoutcon`.

Write $g_a=P(A=a\mid X)$ and $L_a=1\{A=a\}/g_a$. Define $u(z)=\sum_m t(m)b(z,m)$ and $v(m)=\sum_z q(z)b(z,m)$. With $B=B(q,t,b)$, the influence value for $G_{ac}$ is

$$
\begin{aligned}
\phi_{ac}={}&B-G_{ac}+L_a w(Z,M)\{Y-b(Z,M)\}\\
 &+L_a\{u(Z)-B\}+L_c\{v(M)-B\}.
\end{aligned}
$$

We add mass $\epsilon$ at a single record and rescale the original law by $1-\epsilon$. Lean differentiates [each conditional mean](oracle-clt/ProfileInference/MediationContaminate.lean), then the [within-stratum product](oracle-clt/ProfileInference/MediationPath.lean) and finally [the whole average and direct contrast](oracle-clt/ProfileInference/MediationInfluence.lean). The direct effect uses $\phi_{10}-\phi_{00}$ on the same person.

We checked the derivative by central differences at all 122 positive-probability records. The largest absolute error was below $2\times10^{-7}$. In the direct contrast the $Z$ and mediator corrections [share control observations](oracle-clt/ProfileInference/MediationDiagnostic.lean). Their covariance is 0.00352. Using the full covariance matrix gives a reference standard error of 0.06084 for 1,000 observations.

### Which errors survive augmentation?

Let $f,\tilde q,\tilde w,k,V$ be the fitted outcome, confounder law, transport weight, regression for $u$ and baseline prediction. The last two regressions can be fitted separately. Let $r_a=g_a/\hat g_a$ and $r_c=g_c/\hat g_c$. Replace $B$ in the $Z$ correction by $\sum_z\tilde q(z)k(z)$ and in the mediator correction by $V$. We use $v(m)$ computed from $\tilde q,f$ in that correction.

For fixed fits, the conditional mean of the augmented row minus $B$ is the sum of [three errors](oracle-clt/ProfileInference/MediationRemainder.lean).

$$
\begin{aligned}
&\sum_{z,m}\{r_a j(z,m)\tilde w(z,m)-q(z)t(m)\}\{b(z,m)-f(z,m)\}\\
+{}&\sum_z\{q(z)-\tilde q(z)\}\{r_a k(z)-\sum_m t(m)f(z,m)\}\\
+{}&(r_c-1)\{B(\tilde q,t,f)-V\}.
\end{aligned}
$$

In the simulation the treatment and $Z$ regressions given their histories are correctly specified. At their true values the last two lines vanish. The first can remain. The outcome is certain when the denominator in the generator is zero. A [finite logistic predictor](oracle-clt/ProfileInference/MediationDiagnostic.lean) gives a probability strictly below one there.

I solved the population score equations for the other three logistic regressions with just main effects. I divided the outcome weight in each arm by the population mean weight for that arm. Plugging the limits into the normalized one-step formula I get −0.07189. We are off by 0.00209. The program uses a sample mean in each validation fold. Here we assume the stated limits for the regressions and stability of the auxiliary fits.

[`oneStep`](oracle-clt/ProfileInference/MediationInference.lean) and [`targeted`](oracle-clt/ProfileInference/MediationTargeted.lean) give asymptotic Wald coverage under explicit conditions. We require independent sampling, a centered influence value with finite positive variance and measurable fits. For each product above the [product of empirical root mean squared errors](oracle-clt/ProfileInference/MediationProducts.lean) must be $o_p(n^{-1/2})$. After subtracting the bias products, the difference between fitted and oracle rows must have mean $o_p(n^{-1/2})$ and mean square $o_p(1)$. This condition includes any fold normalization. For TMLE, the final three score averages must be $o_p(n^{-1/2})$, and the initial and final augmented rows must agree in empirical mean square. The [interval proof](oracle-clt/ProfileInference/MediationInterval.lean) allows the software to retain the initial rows for its variance estimate. We have not established these conditions for the default learners.

### What does the reported mean measure?

We reran chunks 7–10 of the chapter with `medoutcon` 0.2.4. Both estimates, their standard errors and all returned influence values matched the caches. The one-step fit subtracts its own mean. TMLE subtracts the targeted estimate from contributions computed *before* targeting. The separate one-step call uses different folds.

| Quantity on the TMLE folds | Direct effect |
|---|---:|
| Initial augmented mean | −0.046981 |
| Targeted estimate | −0.067949 |
| Mean reported influence value | 0.020968 |
| Mean recomputed at final fits | 0.001024 |

[`reportMean` and `reportSE`](oracle-clt/ProfileInference/MediationTarget.lean) show why the reported mean equals the difference of the first two rows and why subtracting a constant leaves the standard error unchanged. We recomputed all three scores at the final fits. Both arms met their tolerances. The package standard error was 0.05161. Using the final scores as a diagnostic gave 0.06017.

### Can row order change the targeting step?

In version 0.2.4, `fit_nuisance_v` computes predictions in the order it encounters the two $Z$ values. It assigns the first separate prediction to zero and the second to one. The initial weighted sum uses the correct probabilities in either order. If one comes first, the separate predictions supplied to targeting are reversed.

At a given $M,X$, write $p$ for the probability of $Z=1$ and $b_0,b_1$ for the two predictions. [Before the update](oracle-clt/ProfileInference/MediationTarget.lean) exchanging them changes the weighted mean by $(1-2p)(b_1-b_0)$. After separate logistic updates the [change depends on both updates](oracle-clt/ProfileInference/MediationDiagnostic.lean).

Why use observations 10 and 11? If we take them to the front we see one first in all 20 training sets. Before moving them we saw zero first in all 20. We took the reordered data and ran the program twice. We kept the folds and initial predictions exactly the same and switched just the two labels.

| Reordered sample | TMLE | Reported 95% interval |
|---|---:|---:|
| Package labels | −0.10985 | [−0.21061, −0.00909] |
| Labels assigned by Z value | −0.06860 | [−0.16936, 0.03216] |

Only the first interval excludes zero. The original book estimate of −0.06795 uses the correct labels. The diagnostic changes no installed files.

[Replication](output/chapter20-interventional.md) · [R Markdown](report/chapter20-interventional.Rmd) · [R code](code/interventional.R) · [Edits](output/chapter20-interventional.patch)

## Chapter 21. Causal discovery

[Lean source](CausalEconometricsLean/Discovery.lean). For three discrete variables with positive marginal masses, noncolliderFactorizations proves that the conditional-independence equation for the endpoints yields all three factorizations for the chain, fork and reversed chain, and that the factorizations imply the equation. The theorem colliderWitness gives an exact binary example: two independent fair causes produce a common effect equal to their logical OR. Conditioning on that effect being true makes the causes dependent. The example shows how a collider can be distinguished under the chapter’s assumptions. For the PISA analysis, recolourCovariance proves the matrix identity behind whitening and recolouring given an invertible source Cholesky factor. The synthetic GES input reproduced the target weighted covariance to within 1.82 × 10⁻¹² in R. From 3,890 complete cases and a rounded Kish effective size of 3,481, PC and GES selected the same nine adjacencies. Agreement concerns which pairs are linked. Causal directions require further evidence. Theorem kishResample proves that a common rescaling of the weights preserves Kish effective size and that the effective size cannot exceed the number of rows. All 200 seeded student-row bootstrap fits succeeded. Six of the nine full-sample edges appeared 200 times. GENDER–MATH appeared 199 times, GRADE–GENDER 197 times and IMMIG–GRADE 173 times. Outside the full-sample skeleton, HOMEPOS–GENDER appeared 28 times and IMMIG–GENDER once. These frequencies describe student-row resampling with the observed weights and fixed math scores. The revised PC stopping rule uses neighborhood size. Continue to the next conditioning-set size whenever an eligible neighborhood can supply it, subject to any configured maximum. A level with zero deletions can precede a successful deletion. Theorem pcStoppingWitness gives a positive three-variable binary fork where all pairs are marginally dependent but the children are independent given their parent. The installed pcalg skeleton search uses neighborhood size to determine continuation. Theorem meekR1 verifies the local orientation forced by an incoming arrow on an unshielded triple known to be a noncollider. Re-running the seeded simulation gave 11 true edges. Theorem orientationPenalty gives a correction to the Monte Carlo interpretation. For the chapter’s score, reversing a recovered edge costs two divided by the sum of estimated and true edge counts. All 100 simulations reproduced. Of the 0.07821 mean PC advantage on the orientation-sensitive F1, 0.01399 comes from skeleton F1 and 0.06422 from the difference in reversal penalties (0.10775 for GES and 0.04353 for PC). The smaller GES skeleton score explains only part of the difference. These penalties compare with the generating DAG and give no penalty for an unoriented common edge. The proof below covers PC-stable with a graphical separation oracle.

Theorem `pcParentsSeparate` explains why PC searches among neighbors. In a DAG, conditioning on the parents of X separates X from every other node that is neither a parent nor a descendant. A walk starting through a parent is blocked there. A walk starting through a child can stay open only by continuing along directed edges: opening a collider on that route would require the collider to reach a parent of X, creating a directed cycle. For a nonadjacent pair, at least one endpoint has the other as a nondescendant. Its parents therefore supply a separating set among its neighbors. A maximum conditioning-set size can exclude that set.

Theorem `pcOracleNeighborCriterion` establishes the population skeleton criterion. Suppose the candidate neighbors of each endpoint include its true parents. Search all subsets at both endpoints, excluding the opposite endpoint, using exact graphical separation. The pair survives precisely when it shares an edge in the DAG. A direct edge stays open under every eligible set. For a missing edge, one endpoint’s parents separate the pair. Extra candidate neighbors do not change the conclusion. The theorem describes exhaustive search with exact answers; the chapter’s R analysis uses estimated conditional independences.

Theorem `pcStableLevels` proves skeleton recovery for the chapter’s level-by-level search with exact graphical separation. At each level, PC-stable uses the neighbors available at the start of that level. True edges survive every test, so every node retains its parents. For a missing edge, one endpoint’s parents separate the pair. When the search reaches the size of that parent set, it removes the edge if it is still present. Thus searching through the largest parent count suffices to recover all and only the true adjacencies. This result requires tests at both endpoints and concerns the skeleton before orientation.

Theorem `pcSearchErrorBound` connects the oracle search to the chapter’s finite-sample PC run. Fix the search settings and tie breaking. The probability that the fitted search returns a different graph from the same search with exact answers is at most the sum of the error probabilities over all possible independence queries. The proof allows dependent tests and data-dependent query order. With eight nodes there are 28 unordered pairs and 64 possible conditioning sets per pair, giving 1,792 possible queries before any pruning. The simulation uses a test level of 0.01. To obtain a numerical graph-error bound we would also need the probability of accepting independence for each dependent pair and conditioning set, along with valid error probabilities under the nulls.

For the chapter’s eight-node Gaussian DAG (seed 2025), we compared each test in the fitted PC run with graphical separation on the generating DAG. Five of 293 calls accepted independence for a graphically connected pair given the tested set. Call 277 deleted the true X3–X7 edge after conditioning on X4, X6 and X8 ($p=0.4897$). We also reran PC using exact graphical separation. Its graph agreed entry by entry with the equivalence class computed directly from the generating DAG using `dag2cpdag`. Relative to that graph, fitted PC omitted X3–X7, reversed the compelled arrow from X3 to X8, and oriented the reversible X1–X3 edge from X1 to X3. The chapter’s orientation score gives full credit for this last decision because it agrees with the generating DAG, although the direction is unidentifiable from its conditional independences.

In the simulated graph, X1 has no parents and X3 has only X1 as a parent. This makes X1 to X3 a covered edge: apart from X1, both endpoints have the same parents. Theorem `coveredGaussianScore` gives equal local Gaussian scores in both directions. Theorem `coveredGaussianDensity` shows why. For a nonsingular conditional Gaussian pair, center both nodes at their means given the shared parents. Factoring the joint density as the marginal density of X1 times the conditional density of X3 given X1 gives exactly the same value at every observation as factoring it in reverse. The reverse regression uses its own coefficient and residual variance. Theorem `coveredDiscreteReversal` proves the corresponding distributional result for finite discrete nodes. At each value of the common parents, sum the joint table over the first node to obtain the marginal distribution of the second. Where each such marginal probability is positive, Bayes’ rule gives a normalized reverse conditional distribution. The new factors reproduce every original joint cell, so this change of direction leaves the observational distribution unchanged.

When can we reverse exactly one arrow and keep the same adjacencies and unshielded colliders? Theorems `coveredReversalGraph` and `reversibleEdgeCovered` show that, in a finite DAG, this is possible while preserving acyclicity precisely when the edge is covered. For an arrow from A to B, removing A from B’s parent set must leave exactly A’s parents. The forward proof constructs a new topological order by moving B immediately before A. For the converse, a parent of just one endpoint would either expose a change in an unshielded collider or force a directed cycle. This criterion applies to the chapter’s X1–X3 edge. It concerns one reversal with every other arrow fixed.

The simulation also specifies independent Gaussian disturbances with variance one. If we impose equal disturbance variances as a model assumption, that extra information distinguishes the two directions for this pair. Theorem `coveredEqualNoiseDirection` shows that for forward noise variance $v>0$ and nonzero slope $b$, the reversed root has variance $v(1+b^2)$ and the reversed regression has residual variance $v/(1+b^2)$. One exceeds $v$ and the other falls below it. In the seeded graph the X1 to X3 coefficient is 0.92380. Reversing it requires disturbance variances 1.85341 and 0.53955. PC uses conditional independence and does not impose equal noise variances. Its undirected population edge is therefore consistent with this stronger model identifying a direction.

Theorem `seededOrientationClass` checks every one of the 2,048 orientations of the eleven observed edges in the eight-node simulation. It compares every unshielded triple with the generating graph and removes edges into sinks to check for cycles. Exactly four DAGs survive. Only X1–X3 and X2–X4 can change direction. Each of the four combinations reproduced the generating CPDAG in R. Using the population covariance from the generating coefficients, we regressed each node on its proposed parents. Only the generating DAG gave residual variance one at all eight nodes. Reversing X2–X4 alone gave residual variances 1.45853 and 0.68562 at its endpoints. Theorem `coveredPooledVarianceGap` explains the difference for a common-variance Gaussian fit: a covered reversal increases the sum of the two residual variances by $v b^4/(1+b^2)>0$. The two reversible pairs in this example are disjoint, so their increases add when both edges are reversed.

For any finite skeleton and list of unshielded colliders compatible with a DAG, `checkForcedArrow` decides whether every compatible DAG contains a proposed arrow. It tries vertex ranks from zero through the number of vertices minus one, orients each edge from lower to higher rank, and checks for ties on edges and for the exact specified colliders. Theorem `compressDAGRanks` shows that these bounded ranks suffice to represent every possible ordering. Theorem `checkForcedArrowCorrect` verifies the decision. On a three-node path A–B–C, specifying a collider at B forces A → B. With no collider specified anywhere, both directions of that edge are possible. The exhaustive check provides a reference for small graphs. For inconsistent inputs the universal check is vacuously true, so its interpretation requires at least one compatible DAG.

Theorem `pcDerivationPassesCheck` connects the chapter’s propagation rules directly to this reference check. Supply a symmetric skeleton and the exact list of unshielded colliders. Start with the arrows entering those colliders and repeatedly apply any of the three orientation rules. For every arrow obtained this way, the exhaustive checker returns true on the same input. The proof covers every finite sequence of rule applications, including sequences in which one rule uses an arrow supplied by another.

### Does PC find every forced arrow?

Yes, on a finite skeleton with the exact unshielded colliders of at least one DAG. [`complete`](CausalEconometricsLean/PCComplete.lean) proves both directions for steps 4–5 of Chapter 21. Write $D(x,y)$ when we can derive $x\to y$ by orienting the colliders and applying R1, R2 and R3. Let $\mathcal C$ contain all acyclic orientations of the skeleton with exactly those unshielded colliders. Then

$$
D(x,y)\quad\Longleftrightarrow\quad
x\to y\text{ in every }G\in\mathcal C.
$$

Each time we apply one of the rules we keep all the correct directions, so we get soundness by induction. For completeness pick any line left over. Can we find a DAG in the class for each of the two directions? We can do more. Pick any vertex. We can make every line touching that vertex point away from it in the same compatible DAG.

### How do we orient the remaining lines?

Start with one compatible DAG and give it a topological rank $r$. We call an adjacency a line if neither arrow has a derivation. Suppose $a\to b$ is derived and $b$–$c$ is a line. Then $a$ and $c$ must be adjacent. Otherwise the collider list or R1 would already orient $b$–$c$. [`propagate`](CausalEconometricsLean/PCParents.lean) proves by induction on the derivation of $a\to b$ that we can derive $a\to c$ too. Thus the endpoints of each line have exactly the same derived parents.

Take the neighbors joined by lines to this vertex that come before it in the original order. They have to form a clique of lines. If two of them had no edge between them we would have recorded a collider. If we had derived an arrow between them we would have had to orient a line into the vertex too. We can use this to get a different order.

Call a vertex simplicial if all its remaining line neighbors are joined to one another by lines. [`outside`](CausalEconometricsLean/PCSimplicial.lean) proves we can always remove a simplicial vertex outside any proper clique. To see why, take a highest-ranked vertex. If it belongs to the clique, its neighbors form a new clique that contains all the other members. Delete the highest vertex temporarily and recurse outside this new clique. The selected vertex was never adjacent by a line to the deleted one. If the neighbors already exhaust the remainder, the whole graph is a clique and any vertex outside the original clique works.

Reserve a chosen vertex and [remove the others](CausalEconometricsLean/PCOrder.lean) in this way. Reverse the removal order, putting the reserved vertex first. The resulting order $p$ orients the lines without creating any unshielded collider among them.

To keep the derived arrows, give each vertex the [level](CausalEconometricsLean/PCLevel.lean)

$$
L(v)=\max\bigl(\{0\}\cup\{r(u)+1:D(u,v)\}\bigr).
$$

Levels agree across lines and strictly increase along derived arrows. Use $L$ first and $p$ to break ties. [`extension`](CausalEconometricsLean/PCComplete.lean) proves that the combined order keeps all recorded colliders. A new unshielded collider cannot use one derived arrow and one line, since the derived parent is adjacent to the other endpoint. Repeating the construction with either endpoint first proves reversibility.

### What does the executable search return?

[`saturate`](CausalEconometricsLean/PCRounds.lean) applies all available rules in rounds. Each changing round adds at least one ordered pair, so the number of missing pairs strictly decreases. [`equivalent`](CausalEconometricsLean/PCCheck.lean) proves equality with exhaustive rank search on every realizable input.

I tried every labeled DAG on five vertices, 29,281 in all. In R I got 8,782 classes. Of these 6,426 have triangles. I compared the arrows we got in Lean with the arrows common to every DAG in a class. I got zero differences checking every matrix entry for every class. In our graph on eight nodes we get nine arrows. We still have lines at X1–X3 and X2–X4.

### Which tests can affect recovery?

[`search`](CausalEconometricsLean/PCSearch.lean) records the first separating set found for each deleted pair. At size $k$ it tests subsets from the neighborhoods at the start of that level, allowing either endpoint. [`compatible`](CausalEconometricsLean/PCOracle.lean) proves that these witnesses identify the unshielded colliders. For each unshielded triple the middle vertex is absent from the separating set exactly when both arrows point into it.

[`oraclePC`](CausalEconometricsLean/PCStable.lean) combines skeleton recovery, the separating sets and the three orientation rules. For a finite DAG with a topological order, supply all candidate subsets and search at least through the maximum number of parents. We require [correct separation answers for distinct endpoints outside the conditioning set](CausalEconometricsLean/PCQueries.lean). The output gives the true skeleton and exactly the directions shared by all DAGs with that skeleton and collider list. [`savedEq`](CausalEconometricsLean/PCTable.lean) verifies the implementation that stores a table for each level.

Now give Lean just the 1,792 answers to the separation questions for the DAG we used to generate the data. Can we get the skeleton and the arrows without supplying a single edge? We got the same ones as in the independent comparison. At each size we counted a comparison once if we could make it from either end. We included the ones we could skip if we found a separating set first.

| Conditioning set size | Pairs at start | Eligible comparisons | Pairs removed |
|---:|---:|---:|---:|
| 0 | 28 | 28 | 9 |
| 1 | 19 | 104 | 4 |
| 2 | 15 | 130 | 0 |
| 3 | 15 | 118 | 4 |
| 4 | 11 | 5 | 0 |

Stopping after the first level with no removals would keep four extra edges. [`samePrefix`](CausalEconometricsLean/PCMenu.lean) shows that agreement on the comparisons eligible under the oracle preserves every table through the search. Thus for a symmetric test the [graph error bound](CausalEconometricsLean/PCError.lean) sums the error probabilities of only 385 comparisons here. A fitted run can ask other questions after a mistake. There is no independence assumption between tests. On a fixed graph, if each eligible error probability tends to zero, the probability of a wrong graph tends to zero. A fixed nominal level of 0.01 by itself gives no such guarantee.

[Replication](output/chapter21-orientation.md) · [R Markdown](report/chapter21-orientation.Rmd) · [R enumeration](code/pc_orientation.R) · [Lean orientation driver](code/pc_orientation.lean) · [Lean search driver](code/pc_stable.lean)

### Sink elimination and score comparisons

Can we finish a compatible graph by putting a chosen vertex last? A sink has all its incident arrows pointing in. Thus every pair of its nonadjacent neighbors must be recorded as a collider centered there, and the sink cannot appear as an outer vertex of a recorded collider. Theorem `sinkExtensionCriterion` proves these local checks and compatibility of the remaining graph are sufficient as well as necessary. The proof extends the smaller graph’s ordering while preserving every arrow between its vertices. Theorem `eligibleSinkCanBeLast` then shows that in a realizable instance we may choose any locally eligible sink. Its removal leaves a realizable problem, so this choice requires no backtracking.

Theorem `orderedSinkCanBeLast` addresses a proposed direction for an ambiguous edge. Suppose we require X to precede Y, and at least one compatible DAG satisfies this requirement. We may still place any eligible sink other than X last while preserving the required order. The same argument works for several ordering requirements, provided none requires the chosen sink to precede another vertex. This supplies a step for testing whether proposed directions are jointly feasible.

The executable function `peelCompatible` uses this result to check whether the proposed skeleton and collider list are mutually consistent. It takes the first eligible sink in the supplied vertex list, removes it, and repeats until the graph is empty or no eligible sink remains. Theorem `peelCompatibleCorrect` proves that for a loopless skeleton, a complete vertex list, and at least one step allowed per vertex, acceptance is equivalent to existence of a compatible ordering. This gives a way to check the existence assumption before interpreting the exhaustive forced-arrow test.

For a finite connected skeleton with no triangles, suppose the empty list of unshielded colliders is compatible with at least one DAG. Theorem `colliderFreeRoots` proves that any chosen vertex can be a source. Start at a source of a compatible DAG and move along a path to the chosen vertex. At each step, the next vertex has no other parent because a second parent would form either a triangle or an unshielded collider. Reversing that covered edge therefore gives another compatible DAG. Taking each endpoint of an edge in turn as the source realizes both directions. For this class, PC’s decision to leave every edge unoriented is complete.

Theorem `eligibleSinkCoveredChild` connects sink elimination to individual arrow reversals on a general finite skeleton. Suppose the collider list allows a vertex to be a sink, but in the current compatible DAG it still points to at least one child. Choose its earliest child in the current topological order. Lean proves that this edge is covered. Reversing it therefore preserves the skeleton and every unshielded collider, and reduces the number of arrows pointing out of the chosen vertex by one. This gives a specific first move even when the skeleton contains triangles and the collider list is nonempty.

Theorem `eligibleSinkReversalSequence` verifies the whole sequence. If the chosen vertex starts with $k$ outgoing arrows, it can become a sink in exactly $k$ covered reversals. Each step reverses one of its remaining outgoing arrows and preserves every other edge direction. Every intermediate DAG has the same skeleton and unshielded colliders as the original. The proof also covers $k=0$, when the vertex is already a sink.

Theorem `compatibleDAGTransformation` connects any two finite DAGs with the same skeleton and unshielded colliders by a sequence of covered edge reversals. If the graphs differ, `disagreeingCoveredEdge` selects the tail of a disagreeing arrow as late as possible in the target ordering, then its earliest disagreeing child in the current ordering. Their edge is covered. Reversing it preserves every collider and corrects exactly one disagreement. Repeating reaches the target orientation, reversing each disagreeing edge once. Thus a search starting at any compatible DAG can reach every other one using only covered reversals.

Why can GES score a whole equivalence class? Theorem `equivalentIncrementScore` treats node scores of the form $H(P\cup\{v\})-H(P)-c|P|$, where $P$ is the parent set of vertex $v$. When a covered edge reverses, the two affected terms sum to the same value in either direction. The reversal sequence extends this equality to the total scores of any two DAGs with the same skeleton and unshielded colliders. For the Gaussian example with nonsingular sample covariance, take $H(P)=-(n/2)\log\det S_P$, with $H(\varnothing)=0$, and $c=\log(n)/2$. On the chapter’s 2,000 observations, summing the installed package’s local scores gave −8094.79402718 for each of the four compatible DAGs. The log-determinant calculation gave −64.39041734 for each before adding the common per-node constants. This proves class invariance for the stated score form. Consistency of the greedy search across different classes remains a separate claim.

For a search over finitely many equivalence classes, `improvingClassSearchBound` proves that accepting only strict score improvements prevents a return to any previously visited class. With $K$ candidate classes the search therefore accepts at most $K-1$ moves across its phases. This bound alone leaves open which class the search reaches.

In the eight-variable example, Chapter 21 now checks GES against the global optimum. Theorem `subsetDAGScoreOptimal` verifies the recurrence used for that comparison. We build a DAG in topological order, choosing each vertex’s parents among earlier vertices and adding its local score. If the empty set scores zero and each nonempty subset takes the maximum over all choices of last vertex and parents, the resulting score is attainable and bounds every such DAG score. The R calculation gives −8094.794 at the maximum and −8104.914 for GES. Lean checks the optimization argument. The numerical scores come from running the R chapter.

The revised comparison table also evaluates exact agreement with the generating CPDAG. In `orientationPenalty`, count every shared adjacency whose endpoint types differ as one lost match. The resulting decline from skeleton F1 is twice that count divided by the combined number of estimated and target edges. PC loses two of ten shared adjacencies, lowering its F1 by $4/21$. GES loses one of ten, lowering its F1 by $2/25$. Their exact edge-type F1 scores are 0.762 and 0.720.

Two proofs connect the recurrence directly to graph inputs and outputs. Given a finite DAG with a topological rank, `rankedParentTableScore` admits the sum computed from its actual parents by removing a highest-ranked vertex at each step. Conversely, `orderedScoreHasParentTable` constructs parent sets and a valid topological rank for every score admitted by the recurrence. Thus the maximum in the preceding calculation has an acyclic graph as a witness, including when several graphs tie.

Theorem `regressionVarianceIncrement` verifies the Gaussian step for an arbitrary set of parents. Write $S_P$ for the covariance submatrix on the parents. Adding the child multiplies its determinant by the child’s regression residual variance, $S_{vv}-S_{vP}S_P^{-1}S_{Pv}$. With positive determinants, taking logs gives the node’s contribution as the difference of two log determinants. The empty parent set is included. Theorem `gaussianClassBIC` then proves equality of the penalized Gaussian scores computed from those residual variances across every DAG with the same skeleton and unshielded colliders, provided the covariance matrix has positive principal minors. Terms common to every DAG are omitted from both scores.

Theorem `pcSeparatorCollider` verifies step 4 of PC. Suppose A and C share a neighbor B and a conditioning set blocks every open walk from A to C. If B is a noncollider, the two-edge walk through B stays open unless the set includes B. If both arrows point into B, including B opens that walk. Thus every genuine separating set agrees on whether B is a collider, even when several different sets separate A from C. Using an estimated conditional independence as evidence of graphical separation still requires a statistical argument.

Two more proofs explain which arrows PC can infer after it has found the unshielded colliders. Theorem `meekDirectedPath` shows that when a directed path already runs from A to B, any edge joining its endpoints must point from A to B. The reverse arrow would close a directed cycle. Theorem `meekR3` covers two nonadjacent parents C and D of B. Suppose both also neighbor A, A neighbors B, and C–A–D is known to be a noncollider. If B pointed into A, the paths through B would force both C and D to point into A. That contradicts the recorded noncollider, so A points into B. Both arguments apply to every acyclic completion consistent with the stated orientations and collider information.

Theorem `pcPropagationSound` verifies repeated use of all three rules. Assume a candidate DAG agrees with the starting arrows, contains the specified adjacencies, and respects each recorded unshielded noncollider. Every arrow inferred by any finite sequence of the three rules must occur in that DAG. This includes steps that use earlier inferred arrows. The installed `pcalg::udag2pdagRelaxed` has three propagation rules. The proof addresses their graph logic under compatible inputs. The completeness proof above also establishes the converse for exact skeletons and collider lists.

For a one-parent addition in the Gaussian BIC, `bicParentThreshold` gives a cutoff for the partial correlation after accounting for the existing parents. Adding the parent multiplies the fitted residual variance by $1-r^2$ and adds one parameter. With 2,000 observations the improvement outweighs the penalty when the absolute partial correlation exceeds 0.06159. This compares two local scores with the same data and existing parents. The full GES search also enforces graph constraints.

Theorem `bicAdditionOrdering` compares two admissible one-parent additions using the same observations. Their penalties are identical, and the gain is strictly increasing in the squared partial correlation. From the empty graph in the chapter’s simulation there are 28 distinct pair scores. X3–X8 had the highest absolute correlation (0.76391) and increased the package score by 872.208. X1–X8 was second (0.71286, gain 705.809). The verbose GES run selected X3–X8 first. The manuscript now distinguishes classic two-phase GES from the installed package’s default search with an iterated turning phase. The two settings gave the same final CPDAG on these seeded observations.

Theorem `gaussianParentRSS` proves the residual variance ratio used in the BIC comparison. Regress the candidate parent and outcome on the existing parent columns, including the intercept, and let $r$ be the correlation of their nonzero residuals. After adding the candidate and refitting, the residual sum of squares is the original residual sum of squares times $1-r^2$. The proof compares the optimum with every possible new coefficient and adjustment to the existing parent fit. In the chapter’s 2,000 observations we verified the ratio using separate QR regression fits for all 1,792 pair and conditioning-set combinations. The largest absolute discrepancy was below $5.0\times10^{-16}$.

How small a partial correlation can justify a new parent? Theorem `bicCutoffLimit` proves that the exact cutoff for the **squared** partial correlation, divided by $\log(n)/n$, converges to one. Theorem `bicLocalDecision` gives the implication for a sequence of fitted correlations. If its squared correlation divided by $\log(n)/n$ converges to a value below one, BIC eventually rejects the addition. If it converges to a finite value above one, BIC eventually accepts. The limit value one requires a finer comparison. Theorem `bicFixedSignal` also gives eventual acceptance when the fitted partial correlation converges to any fixed nonzero value. These results compare one candidate parent with the existing parents held fixed. A probability statement about fitted data requires a corresponding statistical convergence result.

Theorems `bicFalseAddition` and `bicMissedAddition` give probability statements for the same one-parent comparison. Under a zero population partial correlation, assume the fitted squared correlation has expectation at most $C/n$ for all sufficiently large $n$. The proof bounds the false-addition probability by $2C/\log n$ eventually, so it converges to zero. Under a fixed nonzero partial correlation, mean-square consistency suffices for the probability of missing the addition to converge to zero. These are assumptions on the estimator’s sampling behavior.

To illustrate the two errors with three existing controls and an intercept, we drew 20,000 Gaussian residual scatter matrices per setting in R (seed 2025), using a two-dimensional Wishart distribution with $n-4$ degrees of freedom, unit variances and residual correlation either zero or 0.15. With zero correlation the BIC added the parent in 471 draws at $n=200$ and 119 at $n=2000$. With correlation 0.15 it missed the parent in 11,242 draws at $n=200$ and two at $n=2000$.

Theorem `bicSimultaneousDecisions` extends the two error results to any fixed finite family of candidate additions satisfying those moment assumptions. The probability of even one wrong decision tends to zero, since it is bounded by the sum of the individual error probabilities. This also covers a search that queries a data-dependent subset. It concerns the signs of score changes. Choosing the largest improvement and establishing where the search terminates require additional arguments.

How close is the chapter’s sample to that simultaneous limit? With seed 2025 and 2,000 observations, we evaluated all 28 variable pairs and all 64 conditioning sets available per pair. We computed population partial correlations from the generating covariance and treated absolute values below $10^{-10}$ as zero. BIC rejected the addition for all 340 population zeros. Of the 1,452 nonzero comparisons, it favored adding the parent for 1,301 and rejected it for 151. These counts cover the full family, including comparisons outside the fitted GES path.

For the Gaussian BIC in equation 4, `coveredGaussianScore` explains one reason GES leaves an edge unoriented. Suppose two nodes have the same other parents. Regress both on those parents and consider their residual covariance matrix. If it is positive definite, the product of the fitted residual variances for either direction equals its determinant. Reversing the edge therefore gives the same likelihood and the same parameter count. In an R example with 200 observations and one common parent, the two BIC values differed by less than 0.000000000001.

Theorem `cancellingPathsIndependent` illustrates why PC needs faithfulness. Let M = X + U and Y = −X + M + V, with X independent of the joint errors (U,V). Holding M fixed, increasing X by one lowers Y by one. Through M the same increase raises Y by one. Substitution gives Y = U + V, so X and Y are marginally independent. Even a perfect independence test would remove the direct X–Y edge in the first stage of PC. As an exact check, giving X, U and V independent equiprobable values −1 and 1 yields the same outcome probabilities (¼, ½, ¼ at −2, 0, 2) for either value of X. This example concerns the algorithm’s assumptions and makes no claim that cancellation occurred in the PISA data.

Theorem `reversibleArrowCheck` gives a certificate for an undirected edge. For an adjacent pair, run the exhaustive forced-arrow check in both directions. Both tests return false exactly when one compatible DAG has the forward arrow and another has the reverse arrow. Inconsistent collider constraints cannot pass this test, since they admit no compatible DAG. This criterion lets us check a line in a reported CPDAG independently of the orientation rules that produced it.

For the eight-node simulation before hiding any variables, `seededPCForcedDirections` derives all nine forced arrows. Eight are incoming arrows of unshielded colliders. The remaining adjacency joins X3 and X8. Since X3 already points to X7 and X7 points to X8, directing X8 toward X3 would close a directed cycle. Rule R2 therefore gives X3 → X8. The exhaustive enumeration above leaves precisely X1–X3 and X2–X4 reversible. Thus the rules recover every forced direction for this particular population graph.

The theorem `reachableCompatibleSource` gives a way to tell when the direction of an edge is ambiguous. Suppose the skeleton has no triangles and we have an orientation with the recorded colliders. Start at a source (a vertex with no incoming arrows). Follow any path that avoids entering a collider center. We can make its endpoint a source while preserving the skeleton and the recorded colliders. If both endpoints of an edge are reachable this way, either direction is compatible with the evidence.

For a triangle-free skeleton with at least one compatible ranked DAG, `triangleFreeForcedArrowDerived` proves that collider orientations and the first propagation rule recover every forced arrow. The proof traces parents upstream. If a second parent points into the same vertex, the two incoming arrows form a collider. If the trace reaches a source first, we can reverse the disputed arrow in a compatible orientation. Thus the arrows left undecided by these rules really can point either way under the stated assumptions.

For the PISA GES fit, `syntheticCovarianceGram` verifies the matrix transformation used to create synthetic rows. Suppose the centered seed sample has invertible covariance and the target covariance has a Cholesky factor. Whitening the seed rows and multiplying by the target factor gives the target sample covariance in exact arithmetic. The synthetic rows encode those second moments. Survey clustering and uncertainty across plausible values still require separate information.

### When does GES recover the true class?

For the large sample result on GES and BIC in Chapter 21 we keep the finite list of observed variables fixed. We use the Gaussian score in equation 4 and a symmetric population covariance matrix with positive principal minors. Here is the faithfulness assumption we use. Take any two variables and any conditioning set. We get zero partial correlation iff the set separates them in the generating DAG.

To check [graphical separation](CausalEconometricsLean/GESMoral.lean) take the two vertices, the ones we condition on and all their ancestors. Join any two parents of the same child. Drop the arrowheads and take out the conditioning vertices. Can we still get from one endpoint to the other? If we can’t they are separated. In Lean we partition what is left. For each child and its parents we have to keep all the members left in the graph on the same side. We can start with a larger set if we include all its parents. When we restrict the partition to the ancestors we still have this property.

Pick any DAG to start the [search](CausalEconometricsLean/GESRun.lean). Say I want to add an edge. I can use any DAG with the same adjacencies and unshielded colliders as the one I have, provided I don’t get a cycle when I add the edge. For deletion I turn this comparison around. In each phase keep making strict improvements as long as we can. We can take the largest improvement if we like but we don’t have to.

Suppose each insertion gains score exactly when the partial correlation given the existing parents is nonzero, and strictly loses score otherwise. Why does this suffice?

1. When forward search stops, each earlier nonparent is separated from the child given its parents. Otherwise adding that nonparent would improve the score. [Combining the separations](CausalEconometricsLean/GESForward.lean) gives the corresponding statements conditional on all other predecessors.
2. Theorem [`transform`](CausalEconometricsLean/GESTransform.lean) transforms the generating DAG into the forward endpoint, using insertions and covered reversals. We take the last target vertex and [make it a sink](CausalEconometricsLean/GESSink.lean). At each reversal we fill in the missing parents needed to cover the edge and [preserve the required partitions](CausalEconometricsLean/GESPreserve.lean). Once the sink has its target parents we continue on the smaller graph.
3. The unpenalized population score cannot decrease along that transformation. The [generating DAG maximizes it](CausalEconometricsLean/GESPopulation.lean), so every insertion along the way leaves it unchanged. Every deletion that improves the fitted score also preserves this maximum. If the current graph is outside the true class, [`Population.deletion`](CausalEconometricsLean/GESBackward.lean) finds the last insertion in a transformation to the current graph. Undoing that insertion in the appropriate representative strictly improves the fitted score. Backward search therefore cannot stop outside the true class.

This argument follows the strategy of [Chickering (2002), Theorems 4 and 15](https://www.jmlr.org/papers/volume3/chickering02b/chickering02b.pdf). Lean proves the transformation from the ordered separation conditions. Theorems [`existsSearch`, `maximizers` and `noTurn`](CausalEconometricsLean/GESGlobal.lean) give existence of an endpoint, identify all global maximizers with the true class under the sign conditions, and rule out a further strict gain from turning. These results concern the full mathematical neighborhoods. We have not verified the package's implementation of its operators.

### How accurate must the covariance be?

Let $P$ denote the current parents of $j$, let $i$ be a candidate parent and write $r$ for their fitted partial correlation given $P$. We [eliminate the parent block](CausalEconometricsLean/GESPair.lean) from the covariance matrix. The determinant of the remaining two-variable block gives the [residual variance ratio](CausalEconometricsLean/GESCorrelation.lean) $1-r^2$. The [score gain](CausalEconometricsLean/GESGain.lean) is

$$
\Delta=-\frac{n}{2}\log(1-r^2)-\frac{\log n}{2}.
$$

Thus the sign is positive for $r^2>t_n=1-\exp(-\log(n)/n)$ and negative for $r^2<t_n$. An exact tie can prevent a deletion. Theorem [`gesConsistency`](CausalEconometricsLean/GESLimit.lean) uses the moment assumptions on the individual fitted partial correlations given above and allows the probability of singular designs to tend to zero. To control ties we [double each null estimate in the probability bound](CausalEconometricsLean/GESStrict.lean). If $4r^2\le t_n$ and $n>1$, then $r^2<t_n$. The search itself uses the original estimate.

We can instead impose one condition on the symmetric fitted covariance $\widehat S_n$. Let $e_n$ be the largest absolute entry of $\widehat S_n-S$. Assume its square is integrable and, eventually,

$$
n E[e_n^2]\le C.
$$

Theorem [`covarianceConsistency`](CausalEconometricsLean/GESCovariance.lean) proves that the probability of a nonpositive principal minor or even one search ending outside the true class tends to zero. Each partial correlation is [differentiable at the population covariance](CausalEconometricsLean/GESSmooth.lean). Since there are finitely many comparisons, [one constant](CausalEconometricsLean/GESLocal.lean) bounds their absolute errors locally by a multiple of $e_n$. For some $D>0$ and all sufficiently large $n$, [$(D e_n)^2\le t_n$ suffices](CausalEconometricsLean/GESRadius.lean) for all the strict signs and positive minors. The probability of violating this inequality is at most $D^2C/(nt_n)$, which tends to zero. The covariance rate is an assumption on the sampling scheme.

In the [R replay](output/chapter21-ges.md) we checked 3,584 directed score differences against `pcalg`. The largest discrepancy was $3.18\times10^{-12}$. We also enumerated every representative of each class visited by our search. Our result agreed with both package settings on the sample and on six comparisons with the population covariance. With exact moments and the penalty for 2,000 observations the search still missed the true class. At 100,000 it recovered the class despite missing 14 of the 1,452 nonzero signals. The weakest absolute population partial correlation was 0.000931801. With the covariance fixed at its population value, the first integer $n\ge 3$ giving every correct sign was 19,322,435. This calculation concerns the penalty alone. It does not give a sample size requirement for recovery.

## Chapter 22. Causal discovery with latent variables

[Lean source](CausalEconometricsLean/LatentDiscovery.lean). We regenerated the chapter’s eight-node DAG with seed 2025 and hid X3 and X6. For each observed pair, observedSkeleton enumerates all subsets of the four remaining observed nodes and checks the d-separation path rule in the full DAG. Lean confirms exactly 10 of the 15 pairs are adjacent, matching an independent run with pcalg::dsep edge for edge. Seven pairs already had a direct edge; the three additional pairs are X1–X7, X4–X8 and X5–X8. The latter two can be checked by tracing inducing paths, so shared hidden parents alone do not describe all the added adjacencies. The graph here is the population target. Theorem projectedAncestry verifies that every adjacent pair in this seeded graph has an ancestor and a descendant, yielding ten directed edges in its ancestral projection. Observational equivalence can still leave their directions unresolved. Across 100 paired R simulations FCI averaged 0.93781 skeleton F1 and 150.46 independence tests, and RFCI averaged 0.94349 and 102.67. The F1 scores tied on 91 draws. RFCI scored higher on eight and lower on one. The mean paired difference was 0.00568 with Monte Carlo standard error 0.00233. The revised discussion reports the paired Monte Carlo standard error. This comparison applies to the simulated graph distribution.

Theorem `projectionSeparations` checks that the projected graph preserves every observed pairwise separation in this example. There are 15 observed pairs and 16 possible conditioning sets per pair. Across all 240 comparisons, the full eight-node DAG and its six-node projection agree. An independent check with R’s pcalg found 35 separations and 205 connections. Thus even complete knowledge of these conditional independences would be compatible with both graphs. It would not reveal that X3 and X6 were hidden.

Can observed independences determine whether X7 precedes X8? Theorem `ambiguousSevenEight` reverses only the arrow between them in the six-node projection. X7 and X8 have the same other parents (X1, X4 and X5). Lean and an independent check using R’s dagitty agree on every one of the 240 pair-and-conditioning-set comparisons across the two directions. Even exact knowledge of those independences leaves this arrow unresolved.

### What survives when we hide variables?

The chapter's `true_mag_amat` routine tests all observed conditioning sets and orients surviving edges by ancestry in the full DAG. We prove the construction for any finite DAG and any observed subset $O$, with no selection variables. We use the ancestral and augmented graph criteria in [Richardson and Spirtes (2002)](https://www.cmu.edu/dietrich/philosophy/docs/spirtes/annals2002.pdf). We work with graphical separation. Reading a population independence test as an exact answer to that question requires the Markov and faithfulness assumptions.

Take a pair $x,y$ and their ancestors, including the hidden ones. Each vertex and its parents form a family. We can move between two families if they share a hidden vertex. Theorem [`noSeparator`](CausalEconometricsLean/MAGAdjacency.lean) says the pair is adjacent precisely when we can get from a family containing $x$ to a family containing $y$ by these moves. If we cannot, one separator is

$$
\bigl(O\cap(\operatorname{an}(x)\cup\operatorname{an}(y))\bigr)
\setminus\{x,y\}.
$$

In words, condition on all other observed ancestors of either endpoint. We need the generating graph to calculate this set directly. We put a tail at an endpoint if it is an ancestor of the other and an arrowhead otherwise. Theorem [`ancestry`](CausalEconometricsLean/MAGAncestry.lean) shows that the directed paths in the projection preserve exactly the original ancestral relations among observed variables.

Theorem [`projection`](CausalEconometricsLean/MAGProjection.lean) goes further. For every pair and every observed conditioning set the two graphs agree on separation. In the full DAG we use the [ancestral moral graph](CausalEconometricsLean/MAGCut.lean). In the mixed graph we color the ancestors of the query. Across an adjacency we must match colors if each end is either unconditioned or an arrowhead. This lets color pass through a conditioned vertex only along two incident arrowheads. Equivalently we link the ends of collider paths before deleting the conditioning set.

To see why the projection suffices, [label each ancestral family](CausalEconometricsLean/MAGRoute.lean) by a first observed descendant reached through hidden vertices. Consecutive labels along a [chain of families](CausalEconometricsLean/MAGConnect.lean) are linked through hidden intersections in the ancestors of those two labels. Choose a shortest such sequence between the observed endpoints. An interior label ancestral to a neighbor could be removed, since its ancestors are already included among the neighbor's ancestors. Thus [each remaining interior vertex is a collider](CausalEconometricsLean/MAGColliders.lean). This lets us [extend the mixed graph's colors](CausalEconometricsLean/MAGLift.lean) to the hidden vertices. In the other direction, if a projected edge has an arrowhead at $x$, no child of $x$ can be an ancestor of either endpoint. The family used at that end must therefore be the family of $x$ itself. Its color gives the required agreement across the head.

### Why does Possible-D-SEP suffice?

After the first search every deleted pair must have a recorded separator. The preliminary graph can still have extra edges. Take a missing edge of the true maximal graph. Within the ancestors of the pair, start at $x$ and follow [simple paths with only colliders in their interiors](CausalEconometricsLean/MAGPath.lean). Collect their other endpoints. This gives D-SEP. It cannot contain $y$, since then no observed separator could work. Theorem [`Maximal.separator`](CausalEconometricsLean/MAGDsep.lean) shows that conditioning on this set separates $x$ from $y$.

The search does not know these ancestors. Instead it allows a step along a preliminary path if the preceding triple forms a triangle or a provisional collider. Every genuine edge remains present. If a true collider on our path is unshielded in the preliminary graph, the recorded separator of its two neighbors [must omit the middle vertex](CausalEconometricsLean/MAGTriple.lean). Otherwise the triple forms a triangle. Thus Possible-D-SEP contains D-SEP. Theorem [`fciSkeleton`](CausalEconometricsLean/MAGPrune.lean) proves that searching its subsets from even one endpoint gives the exact projected skeleton with correct tests. This proves the result for the full menu. Search depth limits can remove the needed comparison.

For RFCI, [`rfciContains`](CausalEconometricsLean/MAGPrune.lean) proves that deletions supported by exact tests can only leave a supergraph of the true skeleton, allowing equality. Theorem [`rfciCheck`](CausalEconometricsLean/MAGRFCI.lean) explains the extra collider tests. Suppose $S$ separates $x$ and $y$, while the pairs $x,b$ and $b,y$ remain connected given $S$. If $b$ belonged to the ancestors of the query, the partition separating $x$ from $y$ would put $b$ on one side and separate it from the other. Thus $b$ cannot be an ancestor of either endpoint or of any member of $S$. The argument allows spurious adjacencies. These proofs concern the mathematical searches and the stated tests. We have not verified the package code.

### Which errors survive exact tests?

How many of the ten did we find in the sample? In the [R replay](output/chapter22-projection.md) I got seven in the initial search and the same seven with FCI and RFCI. All seven have direct edges between the observed variables. We lost the other three right at the start.

| Pair removed | Conditioning set | Sample p-value |
|---|---|---:|
| X1 and X7 | X5 | 0.153 |
| X5 and X8 | X1, X7 | 0.181 |
| X4 and X8 | X1, X7 | 0.118 |

Take each of these pairs and condition on the corresponding set. We still have a connection in the DAG we used to generate the data. With exact tests I got all ten adjacencies both ways. With estimated tests I got agreement on all fourteen endpoint marks, including bidirected edges for X4–X5 and X4–X7. We made X4 a parent of both X5 and X7.

X3 and X6 play different roles. X3 is a common cause of X7 and X8. X6 is a root with just one child, X7. Theorem [`singleChildRoot`](CausalEconometricsLean/MAGRoot.lean) and its application `hiddenRootSix` show that deleting the arrow from X6 changes no separation among the remaining variables. Absorbing X6 into the independent disturbance of X7 increases its variance to 1.881349 and preserves the observed covariance. The [chapter edit](output/chapter22-projection.patch) applies to the R book at `9068c14`.

There is also a difference between FCI and RFCI with perfect tests. In [Colombo et al. (2012), Example 2](https://arxiv.org/pdf/1104.5617#page=17), [`uniqueSeparator`](CausalEconometricsLean/MAGExample.lean) proves that only the set containing all three other observed variables separates X1 from X5. Adding a hidden common parent of X1 and X5 destroys that separation. In R, exactly one of 80 observed comparisons changed. RFCI made the same 88 calls in both graphs and reported a bidirected X1–X5 in both. FCI asked the distinguishing question and removed the edge only in the first graph. An RFCI adjacency alone therefore does not establish the absence of an observed separator.

### What do the orientation rules establish?

We take the observed skeleton and the separating sets from exact tests. We ask what must hold in **every** maximal ancestral graph with those observed separations and no selection variables. In the [Lean definitions](CausalEconometricsLean/PAGClass.lean) a head at $i$ on $i$–$j$ means $i$ is not an ancestor of $j$. A tail means $i$ is an ancestor of $j$. A circle needs two witnesses, one compatible graph with a head there and another with a tail.

In checking each of [Zhang’s orientation rules](https://doi.org/10.1016/j.artint.2008.08.001) we state the premises for the whole class. For instance take an unshielded triple after R0. If a middle mark is still open we know we don’t have a collider. All the graphs in the class agree on this.

* [R0–R3](CausalEconometricsLean/PAGBasic.lean) use unshielded triples and ancestry. In R1, one edge already has a head at the middle of a noncollider. The other edge must have a tail there. In R2 and R3 a contrary mark would force an arrowhead at an ancestor of the opposite endpoint.
* [R4](CausalEconometricsLean/PAGDiscriminate.lean) uses a path from $x$ to $y$ through a final triple $a,b,y$. Every vertex strictly between $x$ and $b$ is a collider on the path and a parent of $y$. These vertices belong to the ancestral graph of the query, and the collider path puts $a$ on the same side as $x$ in a separating partition. The triple is a collider exactly when the separator of $x$ and $y$ omits $b$, even though $a$ and $y$ are adjacent.
* [R5–R10](CausalEconometricsLean/PAGUncovered.lean) use paths and endpoint restrictions. With no selection, the uncovered cycle in R5 would have to contain a collider or a directed cycle. R6 requires two tails on one edge, also impossible. In R7 a tail forces a head opposite it, so R1 applies. For R8–R10 we show how the first directed edge forces the remaining edges along a path of noncolliders.

These are soundness results. To establish that each remaining circle really can vary, we use the complete finite search below. We have not proved that repeated application of the ten rules alone finds every invariant mark on arbitrary graphs. The chapter calls `pcalg::fci` with its default `selectionBias = TRUE`. With `FALSE`, version 2.7.12 disables R5–R7. Both settings returned identical marks on the two oracle examples we checked.

A double arrowhead requires care. Theorem [`invariantDouble`](CausalEconometricsLean/PAGHidden.lean) proves that a bidirected edge in the exact PAG requires a hidden common ancestor in any generating DAG under these assumptions. The chain of families must cross from the ancestors of one endpoint to the ancestors of the other through a hidden vertex. That vertex is an ancestor of both. The projected adjacency also rules out an observed separator. An extra RFCI edge can fail this last conclusion.

### Which circles have witnesses?

We give the [executable search](CausalEconometricsLean/PAGCore.lean) the answers to all legal independence questions about the observed variables. It [derives the skeleton](CausalEconometricsLean/PAGStart.lean) and puts in the first collider heads. Then we try both marks at each endpoint we haven’t settled. For each graph we check [ancestry](CausalEconometricsLean/PAGAncestor.lean) and [separation](CausalEconometricsLean/PAGSeparation.lean) by finite reachability. Why can we skip adjacent pairs in the separation check? They have a direct path. For every missing edge we have an observed separating set in the input. So we also get [maximality](CausalEconometricsLean/PAGCompare.lean) for each graph we keep.

Theorems [`searchSound` and `searchComplete`](CausalEconometricsLean/PAGSearch.lean) prove both directions of the comparison with the full class. The [mark check](CausalEconometricsLean/PAGMarks.lean) retains a head or tail only if all accepted graphs agree. Theorem [`oraclePAG`](CausalEconometricsLean/PAGOracle.lean) gives the result for any finite observed labels mapped injectively into the full DAG. We require a correct oracle table. Exhaustive search is exponential in the number of unresolved endpoints.

In the [independent R check](output/chapter22-orientation.md) for our six observed variables I tried three directions for each of the ten edges. Of 59,049 I get 7,659 after checking ancestry. Tracing simple paths I get exactly 722 with the right answers to all the conditional independence questions. I get the same list of endpoint matrices in Lean. In the PAG I get six arrowheads and fourteen circles. The six arrows go from X1 or X4 into X5, X7 or X8.

| Pair | First to second | Second to first | Bidirected |
|---|---:|---:|---:|
| X2 and X4 | 98 | 526 | 98 |
| X1 and X7 | 361 | 0 | 361 |
| X4 and X7 | 459 | 0 | 263 |
| X7 and X8 | 190 | 190 | 342 |

Count across any row and we get 722. We count each graph once and put no probabilities on them. I tried the smaller example in Colombo et al. as well. There we have just three compatible graphs. Again both enumerations agree with each other and with the oracle FCI marks.

### What does temporal order add?

Suppose we know X2 precedes X4. This excludes X4 as an ancestor of X2. There are 196 compatible graphs left. X2 and X5 are separated given X4. A head at X4 on the X4–X5 edge would make X4 a collider on that two-edge path. Conditioning on X4 would open it. Therefore X4 must be an ancestor of X5. The same reasoning applies to X7 and X8. Theorem [`originalTime`](CausalEconometricsLean/PAGTime.lean) proves this implication for the generating DAG. Theorem `restrictedIff` characterizes the graphs retained by a list of temporal restrictions.

Say all we know about timing is that X7 comes before X8. We have to throw out the 190 graphs with X8 upstream. This still leaves 342 with a bidirected edge and only 190 with X7 upstream. We can’t infer a causal path just from the timing. See the [addition](output/chapter22-orientation.patch) to the R chapter for both examples.

### Which effects can the observed graph identify?

What does the projected arrow from X7 to X8 allow us to estimate? In the generating graph, X3 is an unobserved parent of both variables. Theorem `hiddenBackdoorSevenEight` checks all 16 subsets of X1, X2, X4 and X5. After deleting the causal arrow out of X7, the path through X3 stays open for every subset. Thus none of the observed covariate sets meets the backdoor criterion for this effect in the generating DAG. If we instead treated the six-node directed projection as a DAG with no hidden common causes, its parent set X1, X4 and X5 would block all backdoor paths. Both graphs agree on all 240 observational separation checks above. Choosing the latter adjustment requires an additional causal assumption.

We can quantify the consequence in the generating model. Using its population covariance, we residualized X7 and X8 against X1, X4 and X5. The adjusted slope was 0.48181. The causal effect of increasing X7 by one unit was 0.39937. Hidden X3 accounts for the entire difference of 0.08244. Theorem `hiddenAdjustmentSlope` verifies the finite weighted moment identity: the bias equals the hidden outcome coefficient times the residual cross-moment of X7 and X3 divided by the residual second moment of X7, assuming the outcome disturbance is orthogonal to residual X7. The population calculation uses the generating coefficients and independent unit-variance disturbances.

In the generating linear model, X4 supplies an instrument for X7. Theorem `instrumentFourForSevenEight` checks that X4 and X7 are connected and that deleting the X7 to X8 arrow blocks every marginal path from X4 to X8. Using the generating covariance, the population first-stage slope is 0.55978 and the reduced-form slope is 0.22356. Their ratio is 0.39937, the generating effect. This argument uses the full graph and the linear constant-effect model. The observed ancestral projection contains an X4–X8 adjacency and does not by itself establish the exclusion restriction.

Would a second instrument corroborate the exclusion restriction? X2 predicts X7 through X4. In the generating Gaussian model, its population covariances with X7 and X8 are 0.379056 and 0.151382. Their ratio gives the same 0.39937 estimate as X4. Theorem `upstreamInstrumentTwo` shows that conditioning on X4 separates X2 from both X7 and X8. Theorem `upstreamInstrumentRatio` proves that these two zero partial covariances already force the ratios to agree whenever both first stages are nonzero. Thus the agreement gives no independent check of X4’s exclusion restriction. Conditional on X4, X2 supplies no further variation for the first stage.

Theorem `sevenEightObservationalWitness` gives two Gaussian models with the same observed density and different effects of intervening on X7. Conditional on their shared parents, reversing the X7–X8 edge preserves the joint density at every observation. A unit intervention on X7 shifts the forward outcome mean by the conditional regression slope. In the reverse model X8 is upstream, so its mean stays fixed. We fitted both six-node structural models to the observed population covariance of the eight-node simulation. Both reproduced every covariance entry to within $3 \times 10^{-16}$, with positive disturbance variances. Their intervention effects were 0.48181 and zero. The generating model with hidden X3 and X6 gives a third value, 0.39937. These models show why even the full observed Gaussian distribution leaves the effect unidentified without additional assumptions.

Theorem `cancellingHiddenCauses` checks the warning about interpreting an OLS slope. Let independent hidden variables $U,V$ each take values $-1,1$ with equal probability. Set $X=U+V$ and $Y=\beta X+U-V$. Both hidden variables affect treatment and enter the outcome equation. Their contributions to slope bias cancel exactly, and the population slope equals $\beta$. This example concerns the numerical regression coefficient. It does not determine which marks FCI would return.

## Chapter 23. From graph to estimate

[Lean source](CausalEconometricsLean/GraphToEstimate.lean). For the binary front-door example, binaryFrontDoor factors the fitted contrast into the change in mediator uptake and the mediator–outcome contrast standardized over treatment groups. In the structural model the latter factor is 1.5. The theorem simulationACE verifies that the two treatment-specific confounder means cancel. Re-executing the chapter’s R simulation and bootstrap reproduced a true effect of 0.453, a front-door estimate of 0.499 with a 95% interval [0.432, 0.577], and a naive contrast of 2.083. The general front-door argument and bow counterexample are indexed under Chapter 3. The chapter’s backdoor AIPW estimate also reproduced at 1.990 with a 500-resample percentile interval of 1.942 to 2.043 for a true effect of 2. The discovery-to-estimation code at the end is a template with placeholder data. Theorem unresolvedOrientation illustrates its warning with two binary variables. A fair root and a child that copies it with probability 0.75 generate exactly the same observed cell probabilities in either direction. If treatment is the root, the causal risk difference is 0.5. If outcome is the root, its intervention mean is 0.5 under either treatment and the contrast is zero. Running the template on constructed data for the collider A → Y ← Z preserved both arrow directions and returned one empty adjustment set. Restricting the same data to A and Y returned an undirected edge and zero valid sets. For the collider, colliderEmptyAdjustment proves directly that the observed arm mean equals its intervention mean when the two roots are independent, the second root is finite, and the arm has positive probability.

In the backdoor example, `crudeBackdoorGap` verifies the algebra of the unadjusted contrast. With a constant treatment effect, the bias equals the covariance between the baseline outcome mean and the propensity score divided by the marginal treatment variance. Here both rise with X. By symmetry half the population receives treatment, so the denominator is 0.25. R integration gives a covariance of 0.206621 and a population unadjusted contrast of 2.82648 for a true effect of 2. The seeded sample gives 2.82451 before adjustment and 1.990 with AIPW.

Theorem `frontDoorEstimationError` separates the sample front-door estimate’s deviation from the known effect into errors in its two factors and their product. On the chapter’s 3,000 observations the deviation was +0.04652. Estimating the treatment difference in mediator uptake contributed +0.01205. Estimating the standardized mediator–outcome contrast contributed +0.03358, and their interaction contributed +0.00089. These are contributions to the error on this draw.

Theorem `frontDoorDirectPathGap` tests the assumption that every effect of treatment passes through the mediator. Add a direct effect d times treatment and an interaction k times treatment times mediator to the chapter’s outcome equation. The true total effect exceeds the population front-door functional by the signed quantity d + k[(1 − p)m₁ + p m₀], where p is the treated share and m₁ and m₀ are the two mediator uptake probabilities. For a constant direct effect of 0.2 and no interaction, the population effect rises from 0.45252 to 0.65252. Running the book’s estimator on both versions of the same 3,000 observations gives 0.49905 each time. The additive direct effect cancels from the within-arm mediator comparisons used by the estimator.

Theorem `frontDoorHiddenMediatorGap` checks what happens if the unobserved confounder also affects mediator uptake. We added $0.5U$ to the mediator log odds in the chapter’s generating model and integrated over the standard normal distribution of $U$. The population front-door formula gave 0.83495 and the intervention effect was 0.45103. Two terms explain the excess. The observed difference in uptake overstates the interventional difference, contributing 0.09279. Within each treatment arm, participants with and without the mediator now differ in their average $U$, contributing another 0.29113. These values describe the modified model.

The chapter’s bootstrap evaluates four treatment–mediator cell means in every resample. Theorem `bootstrapCellOmission` counts the ordered samples that omit a given cell. If the cell contains $k$ of $N$ rows, a bootstrap sample of size $n$ misses it with probability $(1-k/N)^n$. On the seeded data the four counts were 553, 893, 113 and 1,441. Conditional on those counts, summing the omission probabilities over all four cells and 500 resamples gives an upper bound of $4.74\times10^{-48}$ for any empty cell. Replaying the chapter’s bootstrap gave at least 84 rows in every cell of every resample. This check concerns support for computing the interval; its repeated-sample coverage is a separate question.

I wanted to see how often the percentile interval would cover if we drew another sample. I drew 500 samples of 3,000 people from the same model and took 500 bootstrap samples from each. I got all four cells every time. We covered the population effect 468 times (93.6%, Monte Carlo standard error 1.09 percentage points). The average width was 0.1491. We also got the estimate and interval in the book to the last digit printed. [Simulation report](output/chapter23-coverage.md).

Theorem `frontDoorDerivative` differentiates the binary front-door formula as the uptake contrast, the treated share and the two within-arm mediator–outcome contrasts vary together. We applied this derivative to the change in each fitted quantity when a single observation receives additional weight. On the chapter’s 3,000 observations the resulting influence values averaged zero to numerical precision. Their sample standard deviation divided by the square root of 3,000 gave a standard error of 0.03995. The normal interval was [0.42075, 0.57735], compared with the reported percentile bootstrap interval [0.432, 0.577].

Theorem `cellMeanContaminationDerivative` verifies the conditional-mean step in that standard error calculation. Moving a small amount of probability to one observation changes a cell mean at a rate equal to its centered outcome divided by the cell probability when it belongs to that cell. The derivative is zero outside the cell. The same calculation with the mediator as outcome gives the treatment-specific uptake derivatives. We checked the resulting influence value for each of the 3,000 observations against a centered finite difference of the entire front-door formula with step size $10^{-7}$. The largest absolute discrepancy was below $1.5\times10^{-9}$.

How much can we learn about the effect if we lose the mediator? In the chapter’s bow graph, with real outcomes and no restrictions on counterfactual outcomes, every real number is a possible average effect. Theorem `bowUnrestrictedEffect` constructs the missing potential outcomes for any proposed effect $c$. For a person observed under treatment, set the missing untreated outcome to the observed outcome minus $c$. For someone observed under control, set the missing treated outcome to the observed outcome plus $c$. This preserves every observed treatment and outcome and makes every individual effect equal to $c$. It applies when we retain only treatment and outcome and assume the bow graph. The chapter’s front-door calculation also observes the mediator and uses additional causal restrictions.

If all potential outcomes lie in a known interval $[L,H]$, the observed data give sharp bounds. Write $p=P(A=1)$ and $f=E[AY-(1-A)Y]$. The lowest possible average effect is $f+(1-p)L-pH$ and the highest is $f+(1-p)H-pL$. Theorem `bowBoundedEffect` verifies both inequalities and shows how to attain every intermediate value. Starting at the lower bound, increase the missing treated outcome for controls and decrease the missing untreated outcome for treated units by the same amount. This raises the average effect by exactly that amount. The range assumption would need a substantive justification for the chapter’s real-valued outcome.

### What do 500 resamples cover?

The chapter reports a nominal 95% front-door interval. Holding the number of bootstrap samples at 500, we obtain limiting coverage between $473/501$ and $475/501$. Both endpoints are below 95%. [Numerical integration](output/chapter23-percentiles.md) gives **94.6269%**. The simulation above estimates coverage at 3,000 people. This calculation lets the number of people grow.

We represent each observation by four cell indicators and four products of those indicators with the outcome. Let $q_{am}$ be the average indicator and $s_{am}$ the average product. Then

$$
p=q_{10}+q_{11},\qquad m_a=\frac{q_{a1}}{q_{a0}+q_{a1}},\qquad
g_a=\frac{s_{a1}}{q_{a1}}-\frac{s_{a0}}{q_{a0}}.
$$

These are the treated share, mediator uptake by arm and the within-arm difference in outcome means. The estimate is $(m_1-m_0)[(1-p)g_0+pg_1]$. Replaying all 500 resamples with the eight averages agreed with the chapter's nested sums to within $2.3\times 10^{-15}$. In the population, the structural model gives $g_0=g_1=1.5$. The target is therefore $1.5(m_1-m_0)$.

What if one of the four cells is empty? In Lean we get zero when we divide by zero. But in [fullCells](oracle-clt/ProfileInference/FrontDoorSupport.lean) we show that almost surely we eventually have all four cells in the study. Given the study the probability we have all four in every one of the 500 resamples goes to one. For [frontDoor500](oracle-clt/ProfileInference/FrontDoorCells.lean) we draw independently from the same distribution. We need positive probability in all four cells, a finite third absolute moment of the outcome, the same contrast within each arm and positive variance for the linear approximation. We can have continuous outcomes.

Fix the study. Draw one row at a time independently with replacement. Pick any linear combination of the eight averages. In [empiricalLimit](oracle-clt/ProfileInference/RowExpansion.lean) we bound the error when we expand its characteristic function to second order. We get almost sure convergence of the first three [sample moments](oracle-clt/ProfileInference/RowLimit.lean) using the absolute third moment. This gives us conditional asymptotic normality. With all the denominators positive in the population we can use the [delta method](oracle-clt/ProfileInference/RowDelta.lean). We [center each refit at the study estimate](oracle-clt/ProfileInference/RowStudy.lean) and [derive the joint limit](oracle-clt/ProfileInference/RowPercentile.lean) with the reflected study error.

After scaling, the limiting experiment has 501 independent standard normals. R interpolates between ranks 13 and 14 at the lower end and 487 and 488 at the upper end, counting from one. The reflected study error has a uniform rank among the 501 values. Taking the outer pair of ranks covers it with probability $475/501$. The inner pair gives $473/501$. [point500](oracle-clt/ProfileInference/FiveHundred.lean) proves the bounds and expresses the interpolated limit as one minus twice the lower miss probability. The decimal value comes from quadrature.


[R replay and quadrature](report/chapter23-percentiles.Rmd) and [manuscript clarification](output/chapter23-percentiles.patch).

### What changes when both regressions are refitted?

In the book we use everybody to fit the logit and the outcome regression. Then we use the very same people to estimate the effect. What coverage do we get for AIPW? In [fitted500](oracle-clt/ProfileInference/BackdoorSolver.lean) we give conditions on the regressions and numerical fits that give us the same limiting coverage as in the front-door example. Here we get both models right. Consistency with just one right wouldn’t suffice for the interval.

Write $s=2A-1$, $e=Y-2A-X$ and $W=s(1+\exp(-sX))$. At the true coefficients the score is $2+We$. We assume independent identically distributed rows. The [model assumptions](oracle-clt/ProfileInference/BackdoorMoments.lean) specify standard normal $X$, a normal residual with variance $1/4$, and the treatment probabilities and first two conditional residual moments through an integration identity. In particular $P(A=1\mid X)=\Lambda(X)$, $E[e\mid A,X]=0$ and $E[e^2\mid A,X]=1/4$.

[Model.center and Model.var](oracle-clt/ProfileInference/BackdoorModel.lean) give

$$
E[2+We]=2,\qquad
E[(We)^2]=\frac{E[2+\exp(X)+\exp(-X)]}{4}
=\frac{1+\exp(1/2)}{2}.
$$

We have 2,000 observations. I get 0.02573 for the implied standard error. Using the sample standard deviation of the oracle score instead I get 0.02647. I get 0.02688 for the standard deviation across the 500 fitted estimates.

We [expand the fitted score](oracle-clt/ProfileInference/BackdoorScore.lean) in the two logit and three least-squares coefficients. All five derivatives have population mean zero. If the largest coefficient error $D$ is at most one, the absolute error after removing the linear term is at most

$$
D^2\exp(-sX+2+|X|)(2+|X|)^2(1+|e|).
$$

The [exponential bounds](oracle-clt/ProfileInference/BackdoorOdds.lean) hold for arbitrarily large covariate values. Normal tails give the required third moments even though treatment probabilities can approach zero and one. If $n^{1/4}D$ tends to zero in probability for each resample, the [linear term and remainder](oracle-clt/ProfileInference/BackdoorRate.lean) disappear on the root-n scale. The [transfer argument](oracle-clt/ProfileInference/BackdoorTransfer.lean) then gives the same percentile limit as for the oracle scores. Theorem [backdoor500](oracle-clt/ProfileInference/BackdoorCoverage.lean) states this version directly.

How accurate must the fits be? Let $z=(1,X)$, $v=(1,A,X)$ and $b(X)=\Lambda(-1-2|X|)$. Check the empirical second-moment matrices of $b(X)z$ and $v$. We require their quadratic forms to bound a positive constant times the squared maximum coefficient norm with probability tending to one. On these samples, the sum of the absolute components of the **averaged** equations $z(\hat p-A)$ and $v(\hat m-Y)$, multiplied by $n^{1/4}$, must tend to zero in probability. The [design inequality](oracle-clt/ProfileInference/BackdoorInformation.lean) and [rates for the equations at truth](oracle-clt/ProfileInference/BackdoorEquation.lean) imply the coefficient condition for measurable fits. The bound allows a weak design on events whose probability vanishes.

### Does the default logit fit meet the score condition?

In the [R replay](output/chapter23-backdoor.md) the smallest eigenvalue across both matrices and all 500 resamples was $0.00186$. The largest sum of absolute averaged residuals was at most $5.86\times10^{-9}$. The fitted score matched the chapter's code to within $4.5\times10^{-16}$.

Here is a sufficient rule. Check the design bound with a fixed $\kappa>0$ and stop only when the sum of absolute averaged residuals $L_n$ satisfies

$$
L_n\leq 1/\sqrt n.
$$

A pass implies $n^{1/4}L_n\leq n^{-1/4}$. Under the same sampling and model assumptions, [checked500](oracle-clt/ProfileInference/BackdoorSolver.lean) gives the percentile limit for measurable fits if each resample's probability of failing either check tends to zero. Coefficients on failures may take arbitrary measurable values. With $\kappa=0.001$, all 500 observed fits passed at $n=2{,}000$. That finite check cannot establish the probability limit.

The chapter uses the default `glm` deviance criterion. In the population calculation the relative deviance change fell below $10^{-8}$ after three updates. [Quadrature and a weighted grid fit](output/chapter23-backdoor.md) both gave a slope score near $-6.89\times10^{-12}$. The error is negligible here. A fixed nonzero error would violate the rate.

Suppose I agree in advance to stop after some fixed number of Newton steps. Will I get the rate we need in this example even if I can do the arithmetic exactly? Look at the population [calculation](report/chapter23-backdoor.Rmd). At positive slopes the score for the slope is increasing and strictly concave. I go past 1 the first time. No matter how many more steps I take I get a number strictly between zero and 1. This argument uses real arithmetic. We don’t know the coverage with the default stopping rule and floating-point arithmetic in the book.

## Appendix. R packages used in the book

I ran all seven examples in package-ecosystem.qmd with the libraries I had installed. What do we have to adjust for in the common-cause DAG? I got X. I got the ggdag plot and the stated front-door functional from causaleffect. I used the seeds and synthetic data for the regression, discovery and SEM templates and did::mpdta for ETWFE. I didn’t try installing from scratch. We checked these calls locally. For the appendix DAG we also proved the finite-stratum adjustment identity in backDoor in [GraphIdentification](CausalEconometricsLean/GraphIdentification.lean) assuming causal factorization and treatment support. We haven’t verified the algorithms in general.

The appendix and Chapter 20 use different coefficient labels in their classical mediation examples. In the appendix’s lavaan syntax, `a` is the treatment-to-mediator coefficient and `c` is the direct coefficient. Using Chapter 20’s seeded observations in the appendix template gives a direct coefficient of 0.285582 and an indirect coefficient product of 0.357160. Their sum, 0.642742, equals the slope from regressing the outcome on treatment alone. Chapter 20’s `fittedPathSum` proves this sample identity under its regression assumptions.

### Does the edge order matter?

The appendix uses two reciprocal edges tagged with the same hidden variable to represent $A\leftrightarrow Y$. In [PackageExample.lean](CausalEconometricsLean/PackageExample.lean), `orderInvariant` proves that a permutation of the tagged edge rows preserves the decoded graph for a fixed vertex order. Theorem `appendixExpression` applies the Chapter 3 ID algorithm and returns the same front-door expression in every permutation of the four input edges.

Our [appendix replay](output/package-examples.md) ran all 24 permutations through `causaleffect`. Choosing the two rows by endpoint gave the expected expression every time. Positions 2 and 4 would have selected the correct pair in just four orders. Theorem `bowNeedsSeparateTags` gives the limitation. When a direct arrow and a confounding edge connect the same pair of vertices, two rows have identical directed endpoints. The direct copy must be labeled separately.

[Reproducible checks](report/package-examples.Rmd) and [input construction](code/package_examples.R).
