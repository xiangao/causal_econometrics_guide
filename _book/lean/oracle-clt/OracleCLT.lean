import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw

open MeasureTheory ProbabilityTheory Filter

namespace CausalEconometrics.Influence

/-- The root-n error of the oracle ATE estimator has a Gaussian limit.
The observed subjects are iid. The oracle augmented outcome has finite
second moment and its expectation equals the population effect. -/
theorem oracleATELimit {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (subject : ℕ → Ω → S)
    (indep : iIndepFun subject P) (ident : ∀ i, IdentDistrib (subject i) (subject 0) P P)
    (score : S → ℝ) (meas : Measurable score) (ψ : ℝ)
    (center : ∫ ω, score (subject 0 ω) ∂P = ψ)
    (moment : MemLp (fun ω => score (subject 0 ω)) 2 P) :
    TendstoInDistribution (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
      ((∑ i ∈ Finset.range n, score (subject i ω)) - n * ψ))
      atTop id (fun _ => P) (gaussianReal 0 (Var[fun ω => score (subject 0 ω); P]).toNNReal) := by
  simpa only [center] using tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun i ω => score (subject i ω)) HasLaw.id moment
    (indep.comp (fun _ => score) (fun _ => meas)) (fun i => (ident i).comp meas)

/-- Consistency of the estimated score variance suffices for consistency of
the reciprocal score standard deviation used in studentization. -/
theorem inverseScaleOfVarianceLimit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (v : ℕ → Ω → ℝ) (σ : ℝ) (positive : 0 < σ)
    (meas : ∀ n, AEMeasurable (v n) P)
    (limit : TendstoInMeasure P v atTop (fun _ => σ^2)) :
    TendstoInMeasure P (fun n ω => (Real.sqrt (v n ω))⁻¹) atTop (fun _ => σ⁻¹) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((Real.continuous_sqrt.measurable.comp_aemeasurable (meas n)).inv).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨sub, inc, ae⟩ := (limit.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub, inc, ?_⟩
  filter_upwards [ae] with ω h
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  change Tendsto _ _ (nhds (Real.sqrt (σ^2))) at hs
  rw [Real.sqrt_sq positive.le] at hs
  exact hs.inv₀ positive.ne'

/-- Slutsky transfer for an asymptotically linear fitted ATE. The inverse
scale is the reciprocal of sqrt(n) times the estimated standard error.
Both the remainder and inverse scale may depend on the same sample. -/
theorem fittedATEStudentizedLimit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (oracle fitted invScale : ℕ → Ω → ℝ)
    (σ : NNReal) (positive : 0 < σ)
    (normal : TendstoInDistribution oracle atTop id (fun _ => P) (gaussianReal 0 (σ^2)))
    (remainder : TendstoInMeasure P (fitted - oracle) atTop 0)
    (scale : TendstoInMeasure P invScale atTop (fun _ => (σ : ℝ)⁻¹))
    (hf : ∀ n, AEMeasurable (fitted n) P) (hs : ∀ n, AEMeasurable (invScale n) P) :
    TendstoInDistribution (fun n ω => fitted n ω * invScale n ω) atTop
      id (fun _ => P) (gaussianReal 0 1) := by
  have h := tendstoInDistribution_of_tendstoInMeasure_sub fitted id normal remainder hf
  have scaled := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop) scale hs

  have eq : (gaussianReal 0 (σ^2)).map (fun z : ℝ => z * (σ : ℝ)⁻¹) =
      gaussianReal 0 1 := by
    simp_rw [← div_eq_mul_inv]
    rw [gaussianReal_map_div_const, zero_div]
    congr 1
    exact div_self (pow_ne_zero 2 positive.ne')
  refine ⟨scaled.forall_aemeasurable, aemeasurable_id, ?_⟩
  have t := scaled.tendsto
  simpa only [id_eq, eq, Measure.map_id] using t

/-- With a positive standard error, coverage of the reported interval
converges to the Gaussian probability between its critical values. -/
theorem fittedWaldCoverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (estimate se : ℕ → Ω → ℝ) (ψ z : ℝ) (hz : 0 ≤ z)
    (positive : ∀ n, ∀ᵐ ω ∂P, 0 < se n ω)
    (normal : TendstoInDistribution (fun n ω => (estimate n ω - ψ) / se n ω)
      atTop id (fun _ => P) (gaussianReal 0 1)) :
    Tendsto (fun n => P {ω | ψ ∈ Set.Icc (estimate n ω - z * se n ω)
      (estimate n ω + z * se n ω)}) atTop
      (nhds (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  letI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have boundary : ((gaussianReal 0 1).map id) (frontier (Set.Icc (-z) z)) = 0 := by
    rw [Measure.map_id, frontier_Icc (by linarith : -z ≤ z)]
    exact ((Set.countable_singleton z).insert (-z)).measure_zero _
  have limit := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    normal.tendsto boundary
  change Tendsto _ _ (nhds (((gaussianReal 0 1).map id) _)) at limit
  rw [Measure.map_id] at limit
  apply limit.congr'
  filter_upwards with n
  change P.map (fun ω => (estimate n ω - ψ) / se n ω) _ = _
  rw [Measure.map_apply_of_aemeasurable (normal.forall_aemeasurable n) measurableSet_Icc]
  apply measure_congr
  filter_upwards [positive n] with ω h
  change (-z ≤ (estimate n ω - ψ) / se n ω ∧ (estimate n ω - ψ) / se n ω ≤ z) ↔ _
  rw [le_div_iff₀ h, div_le_iff₀ h]
  change _ ↔ estimate n ω - z * se n ω ≤ ψ ∧ ψ ≤ estimate n ω + z * se n ω
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- Wald coverage is unaffected by nonpositive standard errors on samples
whose probability vanishes. No finite-sample strict positivity is needed. -/
theorem waldCoverageRareZero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (estimate se : ℕ → Ω → ℝ) (ψ z : ℝ) (hz : 0 ≤ z)
    (rare : Tendsto (fun n => P {ω | se n ω ≤ 0}) atTop (nhds 0))
    (normal : TendstoInDistribution (fun n ω => (estimate n ω - ψ) / se n ω)
      atTop id (fun _ => P) (gaussianReal 0 1)) :
    Tendsto (fun n => P {ω | ψ ∈ Set.Icc (estimate n ω - z * se n ω)
      (estimate n ω + z * se n ω)}) atTop
      (nhds (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  let t := fun n ω => (estimate n ω - ψ) / se n ω
  let ref := fun n => {ω | (0 : ℝ) ∈ Set.Icc (t n ω - z) (t n ω + z)}
  let cover := fun n => {ω | ψ ∈ Set.Icc (estimate n ω - z*se n ω) (estimate n ω + z*se n ω)}
  let bad := fun n => {ω | se n ω ≤ 0}
  have limit : Tendsto (fun n => P (ref n)) atTop
      (nhds (gaussianReal 0 1 (Set.Icc (-z) z))) := by
    simpa [ref] using fittedWaldCoverage P t (fun _ _ => 1) 0 z hz
      (fun _ => Filter.Eventually.of_forall fun _ => zero_lt_one)
      (by simpa [t] using normal)
  have equiv (n ω) (h : 0 < se n ω) : ω ∈ ref n ↔ ω ∈ cover n := by
    change ((estimate n ω - ψ) / se n ω - z ≤ 0 ∧ 0 ≤ (estimate n ω - ψ) / se n ω + z) ↔
      estimate n ω - z*se n ω ≤ ψ ∧ ψ ≤ estimate n ω + z*se n ω
    rw [sub_nonpos, ← neg_le_iff_add_nonneg, div_le_iff₀ h, le_div_iff₀ h]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  have upper := limit.add rare
  have lower := ENNReal.Tendsto.sub limit rare (Or.inr ENNReal.zero_ne_top)
  rw [add_zero] at upper
  rw [tsub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper
  · intro n
    apply tsub_le_iff_right.mpr
    refine (measure_mono ?_).trans (measure_union_le (cover n) (bad n))
    intro ω hw
    by_cases h : 0 < se n ω
    · exact Or.inl ((equiv n ω h).mp hw)
    · exact Or.inr (le_of_not_gt h)
  · intro n
    refine (measure_mono ?_).trans (measure_union_le (ref n) (bad n))
    intro ω hw
    by_cases h : 0 < se n ω
    · exact Or.inl ((equiv n ω h).mpr hw)
    · exact Or.inr (le_of_not_gt h)

/-- A positive probability limit of the root-n scaled standard error
already controls the exceptional samples in the Wald coverage theorem. -/
theorem waldCoverageConsistentScale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (estimate se : ℕ → Ω → ℝ) (ψ z σ : ℝ)
    (hz : 0 ≤ z) (positive : 0 < σ)
    (scale : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * se n ω) atTop (fun _ => σ))
    (normal : TendstoInDistribution (fun n ω => (estimate n ω - ψ) / se n ω)
      atTop id (fun _ => P) (gaussianReal 0 1)) :
    Tendsto (fun n => P {ω | ψ ∈ Set.Icc (estimate n ω - z * se n ω)
      (estimate n ω + z * se n ω)}) atTop
      (nhds (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  apply waldCoverageRareZero P estimate se ψ z hz _ normal
  have tail := tendstoInMeasure_iff_dist.mp scale σ positive
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail
    (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω h
  change se n ω ≤ 0 at h
  change σ ≤ dist (Real.sqrt n * se n ω) σ
  rw [Real.dist_eq, abs_of_nonpos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg n) h])]
  linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg n) h]

/-- ATT ratio limit. The numerator is the root-n empirical mean of the
ATT numerator less treatment times the target. Its fitted version may
differ by a term vanishing in probability. The estimated treated share
may use the same observations. -/
theorem fittedATTShareLimit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (oracle fitted share : ℕ → Ω → ℝ)
    (t : ℝ) (ht : 0 < t) (v : NNReal)
    (normal : TendstoInDistribution oracle atTop id (fun _ => P) (gaussianReal 0 v))
    (remainder : TendstoInMeasure P (fitted - oracle) atTop 0)
    (consistent : TendstoInMeasure P share atTop (fun _ => t))
    (hf : ∀ n, AEMeasurable (fitted n) P) (hs : ∀ n, AEMeasurable (share n) P) :
    TendstoInDistribution (fun n ω => fitted n ω / share n ω) atTop id
      (fun _ => P) (gaussianReal 0 (v / ⟨t^2, sq_nonneg t⟩)) := by
  have invLimit : TendstoInMeasure P (fun n ω => (share n ω)⁻¹) atTop (fun _ => t⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (hs n).inv.aestronglyMeasurable)).2
    intro ns inc
    obtain ⟨sub, mono, ae⟩ := (consistent.comp inc.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨sub, mono, ?_⟩
    filter_upwards [ae] with ω h
    exact h.inv₀ ht.ne'
  have h := tendstoInDistribution_of_tendstoInMeasure_sub fitted id normal remainder hf
  have scaled := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop) invLimit (fun n => (hs n).inv)
  have eq : (gaussianReal 0 v).map (fun z : ℝ => z * t⁻¹) =
      gaussianReal 0 (v / ⟨t^2, sq_nonneg t⟩) := by
    simp_rw [← div_eq_mul_inv]
    rw [gaussianReal_map_div_const, zero_div]
    rfl
  refine ⟨fun n => (hf n).div (hs n), aemeasurable_id, ?_⟩
  simpa only [id_eq, div_eq_mul_inv, eq, Measure.map_id] using scaled.tendsto

/-- A shrinking interval centered on a persistently biased estimator
misses the target asymptotically, even with dependent center and width. -/
theorem biasedIntervalCoverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (estimate width : ℕ → Ω → ℝ) (center target : ℝ) (biased : center ≠ target)
    (consistent : TendstoInMeasure P estimate atTop (fun _ => center))
    (shrinks : TendstoInMeasure P width atTop (fun _ => 0)) :
    Tendsto (fun n => P {ω | target ∈ Set.Icc (estimate n ω - width n ω)
      (estimate n ω + width n ω)}) atTop (nhds 0) := by
  let δ := |center-target| / 2
  have pos : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr biased))
  have hc := tendstoInMeasure_iff_dist.mp consistent δ pos
  have hw := tendstoInMeasure_iff_dist.mp shrinks δ pos
  have both := hc.add hw
  rw [add_zero] at both
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds both
    (fun _ => bot_le)
  intro n
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hit
  change δ ≤ dist (estimate n ω) center ∨ δ ≤ dist (width n ω) 0
  change estimate n ω - width n ω ≤ target ∧ target ≤ estimate n ω + width n ω at hit
  rw [Real.dist_eq, Real.dist_eq, sub_zero]
  by_contra! small
  have gap := abs_sub_le center (estimate n ω) target
  rw [abs_sub_comm center (estimate n ω)] at gap
  have inside : |estimate n ω - target| ≤ width n ω := abs_le.mpr ⟨by linarith [hit.2], by linarith [hit.1]⟩
  dsimp [δ] at small
  linarith [le_abs_self (width n ω)]

/-- Coverage of the fixed-prediction clipping example, from the strong law
for the treatment fraction. For binary A the width below is exactly the
critical value times the sample standard error of the score 1 - 100 A. -/
theorem clippedScoreIntervalLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℕ → Ω → ℝ) (meas : ∀ i, Measurable (A i))
    (integrable : Integrable (A 0) P) (indep : Pairwise (fun i j => IndepFun (A i) (A j) P))
    (ident : ∀ i, IdentDistrib (A i) (A 0) P P)
    (prevalence : ∫ ω, A 0 ω ∂P = 1/200) (z : ℝ) :
    let rate := fun (n : ℕ) ω => (∑ i ∈ Finset.range n, A i ω) / n
    let est := fun n ω => 1 - 100 * rate n ω
    let width := fun n ω => z * 100 * Real.sqrt (rate n ω * (1-rate n ω) / (n-1 : ℝ))
    Tendsto (fun n => P {ω | (0 : ℝ) ∈ Set.Icc (est n ω - width n ω)
      (est n ω + width n ω)}) atTop (nhds 0) := by
  intro rate est width
  have limit := strong_law_ae_real A integrable indep ident
  rw [prevalence] at limit
  have mr (n : ℕ) : Measurable (rate n) := by dsimp [rate]; fun_prop
  apply biasedIntervalCoverage P est width (1-100*(1/200)) 0 (by norm_num)
  · apply tendstoInMeasure_of_tendsto_ae
    · intro n; exact (measurable_const.sub (measurable_const.mul (mr n))).aestronglyMeasurable
    filter_upwards [limit] with ω h
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul h)
  · apply tendstoInMeasure_of_tendsto_ae
    · intro n; dsimp [width]; fun_prop
    filter_upwards [limit] with ω h
    have den : Tendsto (fun n : ℕ => (n : ℝ)-1) atTop atTop :=
      by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    have small := (h.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h)).div_atTop den
    simpa [width, rate] using (small.sqrt.const_mul (z*100))

/-- Strong consistency of the Bessel-corrected sample variance of the oracle scores. -/
theorem oracleSampleVarianceLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (moment : MemLp (X 0) 2 P)
    (indep : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      (((∑ i ∈ Finset.range n, X i ω ^ 2) / n) -
        ((∑ i ∈ Finset.range n, X i ω) / n)^2) / (1 - 1/(n : ℝ)))
      atTop (nhds (Var[X 0; P])) := by
  have sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have first := strong_law_ae_real X (moment.integrable (by norm_num)) indep ident
  have second := strong_law_ae_real (fun i ω => X i ω ^ 2) moment.integrable_sq
    (fun i j hij => (indep hij).comp sq sq) (fun i => (ident i).comp sq)
  filter_upwards [first, second] with ω h₁ h₂
  have denom := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [variance_eq_sub moment]
  simpa [Pi.div_def] using (h₂.sub (h₁.pow 2)).div denom (by norm_num)

/-- A deterministic variance comparison on the evaluation rows. Use centered
scores for both inputs to compare their empirical variances (divisor n). -/
theorem fittedScoreMomentBound {ι : Type*} (s : Finset ι) (fit oracle : ι → ℝ) :
    let avg := fun f : ι → ℝ => s.expect f
    let err := fun i => fit i - oracle i
    (avg (fun i => fit i ^ 2) - avg (fun i => oracle i ^ 2) - avg (fun i => err i ^ 2))^2
      ≤ 4 * avg (fun i => oracle i ^ 2) * avg (fun i => err i ^ 2) := by
  intro avg err
  have cs := Finset.expect_mul_sq_le_sq_mul_sq s oracle err
  have eq : avg (fun i => fit i ^ 2) - avg (fun i => oracle i ^ 2) - avg (fun i => err i ^ 2) =
      avg (fun i => oracle i * err i) + avg (fun i => oracle i * err i) := by
    dsimp only [avg]
    rw [← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib, ← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro i _
    dsimp [err]
    ring
  rw [eq]
  dsimp only [avg]
  nlinarith [cs]

/-- Transfer almost-sure oracle variance consistency to a fitted variance using
the empirical centered score discrepancy, which need only vanish in probability. -/
theorem fittedScoreVarianceLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (fit oracle err : ℕ → Ω → ℝ) (v : ℝ)
    (meas : ∀ n, AEStronglyMeasurable (fit n) P)
    (oracleLimit : ∀ᵐ ω ∂P, Tendsto (fun n => oracle n ω) atTop (nhds v))
    (errLimit : TendstoInMeasure P err atTop (fun _ => 0))
    (bound : ∀ n ω, (fit n ω - oracle n ω - err n ω)^2 ≤ 4 * oracle n ω * err n ω) :
    TendstoInMeasure P fit atTop (fun _ => v) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).2
  intro ns mono
  obtain ⟨sub, inc, ae⟩ := (errLimit.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub, inc, ?_⟩
  filter_upwards [oracleLimit, ae] with ω ho he
  have h := ho.comp (mono.tendsto_atTop.comp inc.tendsto_atTop)
  let k := fun n => ns (sub n)
  change Tendsto (fun n => oracle (k n) ω) atTop (nhds v) at h
  change Tendsto (fun n => err (k n) ω) atTop (nhds 0) at he
  have hu := ((h.const_mul 4).mul he).sqrt
  simp only [mul_zero, Real.sqrt_zero] at hu
  have small : Tendsto (fun n => fit (k n) ω - oracle (k n) ω - err (k n) ω)
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hu.neg) hu
    · intro n
      exact (abs_le.mp (Real.le_sqrt_of_sq_le (by simpa using bound (k n) ω :
        |fit (k n) ω - oracle (k n) ω - err (k n) ω|^2 ≤ _))).1
    · intro n
      exact Real.le_sqrt_of_sq_le (bound (k n) ω)
  simpa using (small.add he).add h

/-- If the empirical centered second moment (divisor n) is consistent, the
R standard error sd(score)/sqrt(n), multiplied by sqrt(n), estimates the
population standard deviation. The formula includes Bessel's correction. -/
theorem fittedSampleSEScale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (v : ℕ → Ω → ℝ) (σ : ℝ) (nonneg : 0 ≤ σ)
    (meas : ∀ n, AEMeasurable (v n) P)
    (consistent : TendstoInMeasure P v atTop (fun _ => σ^2)) :
    let se := fun (n : ℕ) ω => Real.sqrt (v n ω / (1 - 1/(n : ℝ))) / Real.sqrt n
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * se n ω) atTop (fun _ => σ) := by
  intro se
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by dsimp [se]; fun_prop)).2
  intro ns mono
  obtain ⟨sub, inc, ae⟩ := (consistent.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub, inc, ?_⟩
  filter_upwards [ae] with ω h
  let k := fun i => ns (sub i)
  have hk : Tendsto k atTop atTop := mono.tendsto_atTop.comp inc.tendsto_atTop
  change Tendsto (fun i => v (k i) ω) atTop (nhds (σ^2)) at h
  have den := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hk)
  have lim := (h.div den (by norm_num)).sqrt
  simp only [sub_zero, div_one, Real.sqrt_sq nonneg] at lim
  apply lim.congr'
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with i hi
  have pos : 0 < Real.sqrt (k i) := Real.sqrt_pos.2 (by exact_mod_cast hi)
  dsimp [se, Function.comp_def, Pi.div_def, Pi.sub_def]
  rw [mul_comm (Real.sqrt (ns (sub i))), div_mul_cancel₀ _ pos.ne']

end CausalEconometrics.Influence

namespace CausalEconometrics.ContinuousTreatment

/-- Conditional on a fixed design, a linear dose contrast has an exact
Gaussian error law for independent centered unit-variance Gaussian errors. -/
theorem doseContrastGaussian {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (P : Measure Ω) [IsProbabilityMeasure P] (e : I → Ω → ℝ) (w : I → ℝ)
    (normal : ∀ i, HasGaussianLaw (e i) P) (indep : iIndepFun e P)
    (center : ∀ i, ∫ ω, e i ω ∂P = 0) (unit : ∀ i, variance (e i) P = 1) :
    P.map (fun ω => ∑ i, w i * e i ω) = gaussianReal 0 (∑ i, (w i)^2 : ℝ).toNNReal := by
  let z := fun i ω => w i * e i ω
  have law (i) : HasGaussianLaw (z i) P := (normal i).fun_smul (w i)
  have independent : iIndepFun z P := indep.comp (fun i x => w i*x) (fun _ => measurable_const.mul measurable_id)
  have eq := (independent.hasGaussianLaw_fun_sum law).map_eq_gaussianReal
  have avg : (∫ ω, ∑ i, z i ω ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (law i).memLp_two.integrable (by norm_num))]
    simp [z,integral_const_mul,center]
  have var : variance (fun ω => ∑ i, z i ω) P = ∑ i, (w i)^2 := by
    rw [show (fun ω => ∑ i, z i ω) = ∑ i, z i by ext ω; simp]
    rw [IndepFun.variance_sum (fun i _ => (law i).memLp_two)
      (fun i _ j _ h => independent.indepFun h)]
    simp [z,variance_const_mul,unit]
  rw [avg,var] at eq
  exact eq

end CausalEconometrics.ContinuousTreatment

namespace CausalEconometrics.Influence

/-- Mean of the scores fitted on the same n observations. -/
noncomputable def scoreMean (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, s i) / (n : ℝ)

/-- Empirical centered second moment before Bessel's correction. -/
noncomputable def scoreSpread (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  scoreMean n (fun i => s i ^ 2) - (scoreMean n s)^2

noncomputable def scoreSE (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  Real.sqrt (scoreSpread n s / (1 - 1/(n : ℝ))) / Real.sqrt n

private theorem scoreMeanError (n : ℕ) (f x : ℕ → ℝ) :
    (scoreMean n f - scoreMean n x)^2 ≤ scoreMean n (fun i => (f i - x i)^2) := by
  by_cases hn : n = 0
  · simp [hn,scoreMean]
  have h := Finset.expect_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
    (fun i => f i - x i)
  simp only [one_mul,one_pow,Finset.sum_sub_distrib,sub_div,Finset.expect_eq_sum_div_card,
    Finset.card_range,Finset.sum_const,nsmul_eq_mul,mul_one,div_self (show (n : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hn)] at h
  exact h

/-- Empirical mean square closeness transfers variance consistency. The
oracle scores are iid, but the fitted scores may share all training data. -/
theorem scoreSpreadLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (moment : MemLp (X 0) 2 P)
    (indep : Pairwise (fun i j => IndepFun (X i) (X j) P))
    (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (fit : ℕ → ℕ → Ω → ℝ) (meas : ∀ n i, AEMeasurable (fit n i) P)
    (mse : TendstoInMeasure P (fun n ω =>
      scoreMean n (fun i => (fit n i ω - X i ω)^2)) atTop 0) :
    TendstoInMeasure P (fun n ω => scoreSpread n (fun i => fit n i ω))
      atTop (fun _ => Var[X 0; P]) := by
  let first := fun n ω => scoreMean n (fun i => X i ω)
  let second := fun n ω => scoreMean n (fun i => X i ω ^ 2)
  let fitted := fun n ω => scoreMean n (fun i => fit n i ω ^ 2)
  let err := fun n ω => scoreMean n (fun i => (fit n i ω - X i ω)^2)
  have sq : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have raw := strong_law_ae_real (fun i ω => X i ω ^ 2) moment.integrable_sq
    (fun i j hij => (indep hij).comp sq sq) (fun i => (ident i).comp sq)
  have avg := strong_law_ae_real X (moment.integrable (by norm_num)) indep ident
  have lim := fittedScoreVarianceLimit P fitted second err (∫ ω, X 0 ω ^ 2 ∂P)
    (fun n => by dsimp [fitted,scoreMean]; fun_prop) raw mse (fun n ω => by
      simpa only [fitted,second,err,scoreMean,Finset.expect_eq_sum_div_card,Finset.card_range] using
        fittedScoreMomentBound (Finset.range n) (fun i => fit n i ω) (fun i => X i ω))
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    dsimp [scoreSpread,scoreMean]; fun_prop)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := (lim.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨sub',inc',ae'⟩ := (mse.comp (mono.tendsto_atTop.comp inc.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨sub ∘ sub',inc.comp inc',?_⟩
  filter_upwards [ae,ae',avg] with ω h₂ he h₁
  let k := ns ∘ sub ∘ sub'
  have hk : Tendsto k atTop atTop := mono.tendsto_atTop.comp (inc.tendsto_atTop.comp inc'.tendsto_atTop)
  change Tendsto (fun j => err (k j) ω) atTop (nhds 0) at he
  have upper := he.sqrt
  rw [Real.sqrt_zero] at upper
  have diff : Tendsto (fun j => scoreMean (k j) (fun i => fit (k j) i ω) - first (k j) ω)
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using upper.neg) upper
    · intro j
      exact (abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact scoreMeanError _ _ _ :
        |scoreMean (k j) (fun i => fit (k j) i ω) - first (k j) ω|^2 ≤ err (k j) ω))).1
    · intro j
      exact Real.le_sqrt_of_sq_le (scoreMeanError _ _ _)
  have mean : Tendsto (fun j => scoreMean (k j) (fun i => fit (k j) i ω)) atTop
      (nhds (∫ ω, X 0 ω ∂P)) := by
    have base : Tendsto (fun j => first (k j) ω) atTop (nhds (∫ ω, X 0 ω ∂P)) := h₁.comp hk
    simpa only [sub_add_cancel,zero_add] using diff.add base
  rw [variance_eq_sub moment]
  exact (h₂.comp inc'.tendsto_atTop).sub (mean.pow 2)

/-- For n > 1 this is the usual sample standard deviation divided by
sqrt(n). The formula remains defined at the two exceptional indices. -/
theorem scoreSEFormula (n : ℕ) (s : ℕ → ℝ) :
    scoreSE n s = Real.sqrt ((∑ i ∈ Finset.range n, (s i - scoreMean n s)^2) /
      ((n : ℝ) - 1)) / Real.sqrt n := by
  by_cases zero : n = 0
  · simp [zero,scoreSE]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr zero
  have eq : (∑ i ∈ Finset.range n, (s i - scoreMean n s)^2) =
      (n : ℝ) * scoreSpread n s := by
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,scoreSpread,scoreMean]
    field_simp
    ring
  unfold scoreSE
  rw [eq,show (1 - 1 / (n : ℝ)) = ((n : ℝ) - 1) / (n : ℝ) by field_simp,
    div_div_eq_mul_div,mul_comm (scoreSpread n s)]

/-- Joint conclusions for an interval, including the standard error
scale and the studentized limit used to compute its coverage. -/
def WaldLimits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (estimate se : ℕ → Ω → ℝ) (ψ σ z : ℝ) : Prop :=
  TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * se n ω) atTop (fun _ => σ) ∧
  TendstoInDistribution (fun n ω => (estimate n ω - ψ) / se n ω)
    atTop id (fun _ => P) (gaussianReal 0 1) ∧
  Tendsto (fun n => P {ω | ψ ∈ Set.Icc (estimate n ω - z * se n ω)
    (estimate n ω + z * se n ω)}) atTop (nhds (gaussianReal 0 1 (Set.Icc (-z) z)))

/-- The studentized interval from the fitted row scores. Both discrepancy
conditions concern the actual evaluation rows, with no sample splitting.
The variance limit and studentized limit are conclusions of the proof. -/
theorem fittedRowInference {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (moment : MemLp (X 0) 2 P)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (ψ z : ℝ) (hz : 0 ≤ z) (center : ∫ ω, X 0 ω ∂P = ψ)
    (σ : NNReal) (positive : 0 < σ) (variance : Var[X 0; P] = (σ : ℝ)^2)
    (fit : ℕ → ℕ → Ω → ℝ) (meas : ∀ n i, AEMeasurable (fit n i) P)
    (mse : TendstoInMeasure P (fun n ω =>
      scoreMean n (fun i => (fit n i ω - X i ω)^2)) atTop 0)
    (meanError : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      scoreMean n (fun i => fit n i ω - X i ω)) atTop 0) :
    let estimate := fun n ω => scoreMean n (fun i => fit n i ω)
    let se := fun n ω => scoreSE n (fun i => fit n i ω)
    WaldLimits P estimate se ψ σ z := by
  intro estimate se
  let v := fun n ω => scoreSpread n (fun i => fit n i ω)
  have vm (n) : AEMeasurable (v n) P := by dsimp [v,scoreSpread,scoreMean]; fun_prop
  have consistency := scoreSpreadLimit P X moment (fun _ _ h => indep.indepFun h) ident fit meas mse
  rw [variance] at consistency
  have pos : 0 < (σ : ℝ) := positive
  have scale := fittedSampleSEScale P v σ pos.le vm consistency
  let oracle := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ * ((∑ i ∈ Finset.range n, X i ω) - n * ψ)
  let fitted := fun (n : ℕ) ω => Real.sqrt n * (estimate n ω - ψ)
  let inv := fun (n : ℕ) ω => (Real.sqrt n * se n ω)⁻¹
  have normal : TendstoInDistribution oracle atTop id (fun _ => P) (gaussianReal 0 (σ^2)) := by
    have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := X) HasLaw.id moment indep ident
    rw [center,variance,Real.toNNReal_pow pos.le,Real.toNNReal_coe] at clt
    exact clt
  have rem : TendstoInMeasure P (fitted - oracle) atTop 0 := by
    refine TendstoInMeasure.congr (fun n => Filter.Eventually.of_forall fun ω => ?_) (by rfl) meanError
    by_cases hn : n = 0
    · simp [hn,fitted,oracle]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n)).ne'
    simp only [Pi.sub_apply,fitted,oracle,estimate,scoreMean,Finset.sum_sub_distrib]
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have sm (n) : AEMeasurable (se n) P := by
    dsimp [se,scoreSE,scoreSpread,scoreMean]; fun_prop
  have im (n) : AEMeasurable (inv n) P := by dsimp [inv]; fun_prop
  have reciprocal : TendstoInMeasure P inv atTop (fun _ => (σ : ℝ)⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (im n).aestronglyMeasurable)).2
    intro ns mono
    obtain ⟨sub,inc,ae⟩ := (scale.comp mono.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨sub,inc,?_⟩
    filter_upwards [ae] with ω h
    exact h.inv₀ pos.ne'
  have h := fittedATEStudentizedLimit P oracle fitted inv σ positive normal rem reciprocal
    (fun n => by dsimp [fitted,estimate,scoreMean]; fun_prop) im
  have student : TendstoInDistribution (fun n ω => (estimate n ω - ψ) / se n ω)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
    refine TendstoInDistribution.congr (fun n => Filter.Eventually.of_forall fun ω => ?_) (by rfl) h
    by_cases hn : n = 0
    · simp [hn,fitted,inv,se,scoreSE]
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n)).ne'
    dsimp [fitted,inv]
    rw [← div_eq_mul_inv,mul_div_mul_left _ _ hs]
  exact ⟨scale,student,waldCoverageConsistentScale P estimate se ψ z σ hz pos scale student⟩

theorem fittedRowCoverage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (moment : MemLp (X 0) 2 P)
    (indep : iIndepFun X P) (ident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (ψ z : ℝ) (hz : 0 ≤ z) (center : ∫ ω, X 0 ω ∂P = ψ)
    (σ : NNReal) (positive : 0 < σ) (variance : Var[X 0; P] = (σ : ℝ)^2)
    (fit : ℕ → ℕ → Ω → ℝ) (meas : ∀ n i, AEMeasurable (fit n i) P)
    (mse : TendstoInMeasure P (fun n ω =>
      scoreMean n (fun i => (fit n i ω - X i ω)^2)) atTop 0)
    (meanError : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n *
      scoreMean n (fun i => fit n i ω - X i ω)) atTop 0) :
    let estimate := fun n ω => scoreMean n (fun i => fit n i ω)
    let se := fun n ω => scoreSE n (fun i => fit n i ω)
    Tendsto (fun n => P {ω | ψ ∈ Set.Icc (estimate n ω - z * se n ω)
      (estimate n ω + z * se n ω)}) atTop
      (nhds (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  exact (fittedRowInference P X moment indep ident ψ z hz center σ positive variance fit meas
    mse meanError).2.2

end CausalEconometrics.Influence
