import ProfileInference.CoxModel

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

namespace Regular
variable (h : D.Regular P τ)
include h

theorem uniform (data : Sample μ P U) (b : J → ℝ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ r, Valid r n → ∀ i < n,
      |D.denom (fun j => U j ω) r n i b - D.risk P b (D.y (U i ω))| ≤ ε := by
  have m := BLP.Model.strong data (h.massMeas b) (h.mgf b)
  have k := KM.uniformLaw data h.my (h.massMeas b) (h.mgf b) (fun _ => (exp_pos _).le) τ
  have pos (a) : 0 ≤ D.fail b a := by unfold fail mass; split <;> positivity
  have l := KM.uniformLaw data h.my (h.failMeas b) (h.failInt b) pos τ
  filter_upwards [m,k,l] with ω a g j
  intro ε e
  have p : 0 < ε/4 := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp a) _ p,g _ p,j _ p] with n u v w
  intro r hr i hi
  rw [Real.dist_eq] at u
  rw [splitDenom,h.riskFormula]
  have t := h.time (U i ω)
  have f := w _ t true
  have d := w _ t false
  rw [h.noJump] at f
  apply le_trans (fractionalError (hr i hi).1 (hr i hi).2.le u.le (v _ t false) ?_) (by linarith)
  rw [abs_le] at f d ⊢
  constructor <;> linarith! only [f,d]

theorem safe (data : Sample μ P U) (b : J → ℝ) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ r, Valid r n → ∀ i < n,
      D.risk P b τ/2 ≤ D.denom (fun j => U j ω) r n i b := by
  filter_upwards [h.uniform data b] with ω l
  filter_upwards [l _ (half_pos (h.lastPos b))] with n k
  intro r hr i hi
  linarith [(abs_le.mp (k r hr i hi)).1,h.anti b (h.time (U i ω)).2]

end Regular
end Design

end
end CausalEconometrics.Cox
