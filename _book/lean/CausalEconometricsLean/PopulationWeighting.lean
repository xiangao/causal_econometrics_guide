import Mathlib

namespace CausalEconometrics.PopulationWeighting
open MeasureTheory

/-- Equation 7, written for the covariate sigma-algebra. Yarm denotes the
observed outcome multiplied by the arm indicator. Conditional mean exchangeability
and consistency supply its conditional moment as propensity times the
conditional potential-outcome mean. -/
theorem armMean {Ω : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (p Yarm potential : Ω → ℝ)
    (weight : StronglyMeasurable[m] (fun ω => (p ω)⁻¹))
    (positive : ∀ᵐ ω ∂μ, 0 < p ω)
    (moment : μ[Yarm|m] =ᵐ[μ] p * μ[potential|m])
    (hy : Integrable Yarm μ) (hw : Integrable ((fun ω => (p ω)⁻¹) * Yarm) μ)
    (_hp : Integrable potential μ) :
    (∫ ω, (p ω)⁻¹ * Yarm ω ∂μ) = ∫ ω, potential ω ∂μ := by
  have pull := condExp_mul_of_stronglyMeasurable_left weight hw hy
  have equal : μ[(fun ω => (p ω)⁻¹) * Yarm|m] =ᵐ[μ] μ[potential|m] := by
    filter_upwards [pull, moment, positive] with ω h₁ h₂ h₃
    rw [h₁, Pi.mul_apply, h₂, Pi.mul_apply, ← mul_assoc, inv_mul_cancel₀ h₃.ne', one_mul]
  have h := integral_congr_ae equal
  simpa only [integral_condExp hm, Pi.mul_apply] using h

open ProbabilityTheory Set

/-- Chapter 6, IPW balance. Every baseline-measurable set receives its
population mass in each arm after weighting by the inverse true arm
probability. No outcome or outcome exchangeability assumption is needed. -/
theorem weightedArmBalance {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (arm s : Set Ω) (ha : MeasurableSet[m₀] arm) (hs : MeasurableSet[m] s)
    (pos : ∀ᵐ ω ∂μ, 0 < (μ⟦arm | m⟧) ω)
    (weighted : Integrable ((fun ω => ((μ⟦arm | m⟧) ω)⁻¹) * arm.indicator (1 : Ω → ℝ)) μ) :
    (∫ ω in s, ((μ⟦arm | m⟧) ω)⁻¹ * arm.indicator (1 : Ω → ℝ) ω ∂μ) = μ.real s := by
  letI : MeasurableSpace Ω := m₀
  have pull := condExp_mul_of_stronglyMeasurable_left
    (stronglyMeasurable_condExp.measurable.inv.stronglyMeasurable) weighted
    ((integrable_const (1 : ℝ)).indicator ha)
  have one : μ[((fun ω => ((μ⟦arm | m⟧) ω)⁻¹) * arm.indicator (1 : Ω → ℝ))|m]
      =ᵐ[μ] (1 : Ω → ℝ) := by
    filter_upwards [pull,pos] with ω h hp
    exact h.trans (inv_mul_cancel₀ hp.ne')
  change (∫ ω in s, ((fun t => ((μ⟦arm | m⟧) t)⁻¹) * arm.indicator (1 : Ω → ℝ)) ω ∂μ) = _
  rw [← setIntegral_condExp hm weighted hs]
  calc
    _ = ∫ _ in s, (1 : ℝ) ∂μ := integral_congr_ae (ae_restrict_of_ae one)
    _ = _ := by simp

/-- Reweight the source arm to the target arm. Only profiles with positive
target probability require positive source probability. For complementary
arms, the numerator and denominator give the usual treatment odds. -/
theorem targetArmBalance {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (source target s : Set Ω) (hSrc : MeasurableSet[m₀] source) (hTar : MeasurableSet[m₀] target)
    (hs : MeasurableSet[m] s)
    (support : ∀ᵐ ω ∂μ, (μ⟦source | m⟧) ω = 0 → (μ⟦target | m⟧) ω = 0)
    (weighted : Integrable ((fun ω => (μ⟦target | m⟧) ω / (μ⟦source | m⟧) ω) *
      source.indicator (1 : Ω → ℝ)) μ) :
    (∫ ω in s, ((μ⟦target | m⟧) ω / (μ⟦source | m⟧) ω) *
      source.indicator (1 : Ω → ℝ) ω ∂μ) = ∫ ω in s, target.indicator (1 : Ω → ℝ) ω ∂μ := by
  letI : MeasurableSpace Ω := m₀
  let w := fun ω => (μ⟦target | m⟧) ω / (μ⟦source | m⟧) ω
  have hw : StronglyMeasurable[m] w :=
    (stronglyMeasurable_condExp.measurable.div stronglyMeasurable_condExp.measurable).stronglyMeasurable
  have pull := condExp_mul_of_stronglyMeasurable_left hw weighted
    ((integrable_const (1 : ℝ)).indicator hSrc)
  have equal : μ[w * source.indicator (1 : Ω → ℝ)|m] =ᵐ[μ] μ⟦target | m⟧ := by
    filter_upwards [pull,support] with ω eq supp
    rw [eq]
    change _ / _ * (μ⟦source | m⟧) ω = _
    by_cases zero : (μ⟦source | m⟧) ω = 0
    · simp [zero,supp zero]
    · exact div_mul_cancel₀ _ zero
  change (∫ ω in s, (w * source.indicator (1 : Ω → ℝ)) ω ∂μ) = _
  rw [← setIntegral_condExp hm weighted hs]
  exact (integral_congr_ae (ae_restrict_of_ae equal)).trans
    (setIntegral_condExp (μ := μ) hm ((integrable_const (1 : ℝ)).indicator hTar) hs)

/-- Standardization averages the observed conditional CDF over the target
covariates. This version allows arbitrarily small positive arm probabilities. -/
theorem standardizedCDF {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (W : Ω → Bool) (d : Bool) (Y V : Ω → ℝ) (t : ℝ)
    (hw : Measurable[m₀] W) (hv : Measurable[m₀] V)
    (indep : CondIndepFun m hm W V μ)
    (consistent : ∀ ω, W ω = d → Y ω = V ω)
    (pos : ∀ᵐ ω ∂μ, 0 < (μ⟦W ⁻¹' {d} | m⟧) ω)
    : (∫ ω, (μ⟦(W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t) | m⟧) ω /
        (μ⟦W ⁻¹' {d} | m⟧) ω ∂μ) = μ.real (V ⁻¹' Iic t) := by
  have same : (W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t) = (W ⁻¹' {d}) ∩ (V ⁻¹' Iic t) := by
    ext ω
    change (W ω = d ∧ Y ω ≤ t) ↔ (W ω = d ∧ V ω ≤ t)
    by_cases h : W ω = d
    · rw [consistent ω h]
    · simp [h]
  rw [same]
  have joint := (condIndepFun_iff_condExp_inter_preimage_eq_mul (mΩ := m₀) (hm' := hm) (μ := μ) hw hv).mp indep
    {d} (Iic t) (measurableSet_singleton d) measurableSet_Iic
  rw [← integral_indicator_one (hv measurableSet_Iic), ← integral_condExp hm (f := (V ⁻¹' Iic t).indicator (1 : Ω → ℝ))]
  apply integral_congr_ae
  filter_upwards [joint, pos] with ω h hp
  rw [h]
  exact mul_div_cancel_left₀ _ hp.ne'

/-- Chapter 1, marginal distributions. For any threshold, arm-specific
conditional independence factors the joint indicator moment. Consistency
then permits observed outcomes in the weighted CDF. -/
theorem armCDF {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (W : Ω → Bool) (d : Bool) (Y V : Ω → ℝ) (t : ℝ)
    (hw : Measurable[m₀] W) (hv : Measurable[m₀] V)
    (indep : CondIndepFun m hm W V μ)
    (consistent : ∀ ω, W ω = d → Y ω = V ω)
    (pos : ∀ᵐ ω ∂μ, 0 < (μ⟦W ⁻¹' {d} | m⟧) ω)
    (weighted : Integrable ((fun ω => ((μ⟦W ⁻¹' {d} | m⟧) ω)⁻¹) *
      ((W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t)).indicator 1) μ) :
    (∫ ω, ((μ⟦W ⁻¹' {d} | m⟧) ω)⁻¹ *
      ((W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t)).indicator (1 : Ω → ℝ) ω ∂μ) =
      μ.real (V ⁻¹' Iic t) := by
  have same : (W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t) = (W ⁻¹' {d}) ∩ (V ⁻¹' Iic t) := by
    ext ω
    change (W ω = d ∧ Y ω ≤ t) ↔ (W ω = d ∧ V ω ≤ t)
    by_cases h : W ω = d
    · rw [consistent ω h]
    · simp [h]
  rw [same] at weighted ⊢
  have joint := (condIndepFun_iff_condExp_inter_preimage_eq_mul (mΩ := m₀) (hm' := hm) (μ := μ) hw hv).mp indep
    {d} (Iic t) (measurableSet_singleton d) measurableSet_Iic
  rw [← integral_indicator_one (hv measurableSet_Iic)]
  letI : MeasurableSpace Ω := m₀
  refine armMean (m₀ := m₀) μ hm _ _ _ (stronglyMeasurable_condExp.measurable.inv.stronglyMeasurable) pos joint ?_ weighted ?_
  · exact (integrable_const (1:ℝ)).indicator ((hw (measurableSet_singleton d)).inter (hv measurableSet_Iic))
  · exact (integrable_const (1:ℝ)).indicator (hv measurableSet_Iic)

/-- Left quantile at an interior probability level. -/
noncomputable def leftQuantile (F : ℝ → ℝ) (q : Set.Ioo (0 : ℝ) 1) : ℝ :=
  sInf {t | (q : ℝ) ≤ F t}

/-- Chapter 1, marginal QTE. Apply the arm CDF identity separately before
taking the difference of the two left quantiles. -/
theorem marginalQTE {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (W : Ω → Bool) (Y : Ω → ℝ) (V : Bool → Ω → ℝ)
    (hw : Measurable[m₀] W) (hv : ∀ d, Measurable[m₀] (V d))
    (indep : ∀ d, CondIndepFun m hm W (V d) μ)
    (consistent : ∀ d ω, W ω = d → Y ω = V d ω)
    (pos : ∀ d, ∀ᵐ ω ∂μ, 0 < (μ⟦W ⁻¹' {d} | m⟧) ω)
    (weighted : ∀ d (t : ℝ), Integrable ((fun ω => ((μ⟦W ⁻¹' {d} | m⟧) ω)⁻¹) *
      ((W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t)).indicator 1) μ)
    (q : Set.Ioo (0 : ℝ) 1) :
    let F := fun (d : Bool) (t : ℝ) => ∫ ω, ((μ⟦W ⁻¹' {d} | m⟧) ω)⁻¹ *
      ((W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t)).indicator (1 : Ω → ℝ) ω ∂μ
    leftQuantile (F true) q - leftQuantile (F false) q =
      leftQuantile (fun t => μ.real ((V true) ⁻¹' Iic t)) q -
      leftQuantile (fun t => μ.real ((V false) ⁻¹' Iic t)) q := by
  dsimp only
  letI : MeasurableSpace Ω := m₀
  have identity := fun (d : Bool) (t : ℝ) => armCDF μ hm W d Y (V d) t hw (hv d) (indep d) (consistent d) (pos d) (weighted d t)
  simp_rw [identity]

/-- Chapter 1 QTE by standardization, under pointwise almost-sure overlap. -/
theorem standardizedQTE {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (W : Ω → Bool) (Y : Ω → ℝ) (V : Bool → Ω → ℝ)
    (hw : Measurable[m₀] W) (hv : ∀ d, Measurable[m₀] (V d))
    (indep : ∀ d, CondIndepFun m hm W (V d) μ)
    (consistent : ∀ d ω, W ω = d → Y ω = V d ω)
    (pos : ∀ d, ∀ᵐ ω ∂μ, 0 < (μ⟦W ⁻¹' {d} | m⟧) ω)
    (q : Set.Ioo (0 : ℝ) 1) :
    let F := fun (d : Bool) (t : ℝ) => ∫ ω, (μ⟦(W ⁻¹' {d}) ∩ (Y ⁻¹' Iic t) | m⟧) ω /
      (μ⟦W ⁻¹' {d} | m⟧) ω ∂μ
    leftQuantile (F true) q - leftQuantile (F false) q =
      leftQuantile (fun t => μ.real ((V true) ⁻¹' Iic t)) q -
      leftQuantile (fun t => μ.real ((V false) ⁻¹' Iic t)) q := by
  dsimp only
  letI : MeasurableSpace Ω := m₀
  have identity := fun (d : Bool) (t : ℝ) =>
    standardizedCDF μ hm W d Y (V d) t hw (hv d) (indep d) (consistent d) (pos d)
  simp_rw [identity]

/-- The unnormalized IPW imbalance for a feature is the logistic score
residual reweighted by the inverse Bernoulli variance, row by row. -/
theorem sampleIPWBalanceGap {I : Type*} [Fintype I] (a p x : I → ℝ)
    (lo : ∀ i, 0 < p i) (hi : ∀ i, p i < 1) :
    (∑ i, x i * a i / p i) - (∑ i, x i * (1-a i)/(1-p i)) =
      ∑ i, x i * (a i-p i)/(p i*(1-p i)) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(lo i).ne', sub_ne_zero.mpr (hi i).ne']
  ring

/-- With an intercept and a feature in the unpenalized logistic fit, the
two score equations give exact finite-sample overlap-weighted mean balance. -/
theorem logisticOverlapBalance {I : Type*} [Fintype I] (a p x : I → ℝ)
    (intercept : ∑ i, (a i-p i) = 0)
    (feature : ∑ i, (a i-p i)*x i = 0)
    (mass : 0 < ∑ i, a i*(1-p i)) :
    let treated := fun i => a i*(1-p i)
    let control := fun i => (1-a i)*p i
    (∑ i, treated i) = ∑ i, control i ∧ 0 < ∑ i, control i ∧
      (∑ i, treated i*x i)/(∑ i, treated i) =
      (∑ i, control i*x i)/(∑ i, control i) := by
  intro treated control
  have weights : (∑ i, treated i) = ∑ i, control i := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← intercept]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [treated,control]
    ring
  have totals : (∑ i, treated i*x i) = ∑ i, control i*x i := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib, ← feature]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [treated,control]
    ring
  exact ⟨weights,weights ▸ mass,by rw [weights,totals]⟩

end CausalEconometrics.PopulationWeighting
