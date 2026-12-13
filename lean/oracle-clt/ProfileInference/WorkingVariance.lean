import ProfileInference.TableVariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : I → ℝ} {U : ℕ → Ω → ℝ} {F W : (I → ℝ) → ℝ}

/-- Coverage using a continuous working variance W, even when it
differs from the variance of the full derivative. -/
def WorkingCoverage (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : I → ℝ)
    (F W : (I → ℝ) → ℝ) (θ V z : ℝ) :=
  let est := fitted U p F
  let se := analyticSE U p W
  let c := z * (Real.sqrt (W p) / Real.sqrt V)
  Tendsto (fun n => P {ω | θ ∈ Set.Icc (est n ω - z * se n ω)
    (est n ω + z * se n ω)}) atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-c) c)))

theorem UniformSeeds.workingCoverage (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) (cw : ContinuousAt W p)
    (wpos : 0 < W p) (pos : 0 < deltaVariance F p) {z : ℝ} (hz : 0 ≤ z) :
    WorkingCoverage P U p F W (F p) (deltaVariance F p) z := by
  let k := Real.sqrt (W p) / Real.sqrt (deltaVariance F p)
  have kp : 0 < k := div_pos (Real.sqrt_pos.mpr wpos) (Real.sqrt_pos.mpr pos)
  let V := fun q => k⁻¹^2 * W q
  have cv : ContinuousAt V p := continuousAt_const.mul cw
  have eq : V p = deltaVariance F p := by
    unfold V k
    rw [inv_div,div_pow,Real.sq_sqrt pos.le,Real.sq_sqrt wpos.le,div_mul_cancel₀ _ wpos.ne']
  have law := h.waldOfVariance hp df cv eq (eq.symm ▸ pos) (z*k) (mul_nonneg hz kp.le)
  have same (n ω) : z*k * analyticSE U p V n ω = z * analyticSE U p W n ω := by
    unfold analyticSE V
    rw [mul_div_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr kp.le)]
    field_simp
  unfold WorkingCoverage
  have result := law.2.2
  simp_rw [same] at result
  exact result

end
end CausalEconometrics.Bootstrap
