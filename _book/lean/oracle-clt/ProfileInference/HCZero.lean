import ProfileInference.TableVariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : I → ℝ} {U : ℕ → Ω → ℝ} {F W : (I → ℝ) → ℝ}

/-- Sandwich standard error without a degrees of freedom correction. -/
def hcZero (U : ℕ → Ω → ℝ) (p : I → ℝ) (V : (I → ℝ) → ℝ) (n : ℕ) (ω : Ω) :=
  Real.sqrt (V (table U p n ω)) / Real.sqrt n

theorem UniformSeeds.hcWald (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) (vc : ContinuousAt W p) (agree : W p = deltaVariance F p)
    (pos : 0 < W p) (z : ℝ) (hz : 0 ≤ z) :
    Influence.WaldLimits P (fitted U p F) (hcZero U p W) (F p) (Real.sqrt (W p)) z := by
  let σ : NNReal := ⟨Real.sqrt (W p),Real.sqrt_nonneg _⟩
  have sp : 0 < (σ : ℝ) := Real.sqrt_pos.mpr pos
  have sq : (σ : ℝ)^2 = W p := Real.sq_sqrt pos.le
  have mv (n) := tableStatistic (h.tableMeas p n) (tableRational _ _ _) W
  have ms (n) : Measurable (hcZero U p W n) := (mv n).sqrt.div_const _
  have lim := h.samplingLimit hp df
  rw [← agree,← sq,Real.toNNReal_pow sp.le,Real.toNNReal_coe] at lim
  refine waldFromScale σ sp ms (by simp [hcZero]) ?_ lim z hz
  apply tendstoInMeasure_of_tendsto_ae (fun n => (measurable_const.mul (ms n)).aestronglyMeasurable)
  filter_upwards [h.law hp] with ω hw
  apply (vc.tendsto.comp hw).sqrt.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Pi.mul_apply,hcZero]
  rw [mul_div_cancel₀ _ (by positivity : Real.sqrt n ≠ 0)]

/-- Coverage using a continuous working variance W, even when it
differs from the variance of the full derivative. -/
def HCZeroCoverage (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : I → ℝ)
    (F W : (I → ℝ) → ℝ) (θ V z : ℝ) :=
  let est := fitted U p F
  let se := hcZero U p W
  let c := z * (Real.sqrt (W p) / Real.sqrt V)
  Tendsto (fun n => P {ω | θ ∈ Set.Icc (est n ω - z * se n ω)
    (est n ω + z * se n ω)}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-c) c)))

theorem UniformSeeds.hcCoverage (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) (cw : ContinuousAt W p)
    (wpos : 0 < W p) (pos : 0 < deltaVariance F p) {z : ℝ} (hz : 0 ≤ z) :
    HCZeroCoverage P U p F W (F p) (deltaVariance F p) z := by
  let k := Real.sqrt (W p) / Real.sqrt (deltaVariance F p)
  have kp : 0 < k := div_pos (Real.sqrt_pos.mpr wpos) (Real.sqrt_pos.mpr pos)
  let V := fun q => k⁻¹^2 * W q
  have cv : ContinuousAt V p := continuousAt_const.mul cw
  have eq : V p = deltaVariance F p := by
    unfold V k
    rw [inv_div,div_pow,Real.sq_sqrt pos.le,Real.sq_sqrt wpos.le,div_mul_cancel₀ _ wpos.ne']
  have law := h.hcWald hp df cv eq (eq.symm ▸ pos) (z*k) (mul_nonneg hz kp.le)
  have same (n ω) : z*k * hcZero U p V n ω = z * hcZero U p W n ω := by
    unfold hcZero V
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr kp.le)]
    field_simp
  unfold HCZeroCoverage
  have result := law.2.2
  simp_rw [same] at result
  exact result

end
end CausalEconometrics.Bootstrap
