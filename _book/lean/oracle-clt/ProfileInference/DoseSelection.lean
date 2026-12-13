import ProfileInference.DosePolynomial
import ProfileInference.DoseResponse

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

namespace Example

theorem groupDerivative (a b d : ℝ) :
    HasDerivAt (fun t => (model a b).att t d)
      (1 - a*d - b*d*(1/12 + (d-3/2)^2)) d := by
  have u := hasDerivAt_id' d
  have v := u.const_sub d
  have w := ((u.sub_const (3/2 : ℝ)).mul_const (d-3/2)).const_add (1/12 : ℝ)
  have h := (u.add ((u.const_mul a).mul v)).add (((u.const_mul b).mul v).mul w)
  simp only [model,surfaceGain,noTrend,sub_zero]
  apply h.congr_deriv
  simp only [Pi.mul_apply]
  ring

theorem averageDerivative (a b d : ℝ) :
    HasDerivAt ((model a b).ate mix) (1 + a*(3/2-2*d)) d := by
  rw [response]
  have h := hasDerivAt_id' d
  apply (h.add ((h.const_mul a).mul (h.const_sub (3/2 : ℝ)))).congr_deriv
  ring

theorem observed (a b : ℝ) {d : ℝ} (hd : d ∈ Ioo (1:ℝ) 2) :
    curve ((model a b).law mix) d = d := by
  have hc : ContinuousAt (model a b).diagonal d := by rw [diag]; exact continuousAt_id
  rw [curve,((reg a b).recoverOwn design (pt a b) (interior hd) hc).limUnder_eq,diag]

theorem observedDerivative (a b : ℝ) {d : ℝ} (hd : d ∈ Ioo (1:ℝ) 2) :
    HasDerivAt (curve ((model a b).law mix)) 1 d :=
  (hasDerivAt_id' d).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds hd) fun _ hx => observed a b hx)

/-- At 7/4 the data identify a slope of +1. One compatible population
response has slope -1. Ordinary trends hold everywhere in the example. -/
theorem opposite :
    (model 0 0).law mix = (model 1 0).law mix ∧
    HasDerivAt ((model 0 0).ate mix) 1 (7/4) ∧
    HasDerivAt ((model 1 0).ate mix) (-1) (7/4) ∧
    HasDerivAt (curve ((model 1 0).law mix)) 1 (7/4) := by
  exact ⟨sameLaw _ _ _ _,(averageDerivative _ _ _).congr_deriv (by norm_num),
    (averageDerivative _ _ _).congr_deriv (by norm_num),observedDerivative _ _ (by norm_num)⟩

/-- Strong trends identify the population response, but leave the
movement of a fixed group's response free even on a smooth surface. -/
theorem strongSelection (r : ℝ) :
    ∃ M : Study Unit, M.Regular mix ∧ M.parallel mix ∧ M.strong mix ∧
      M.law mix = (model 0 0).law mix ∧
      HasDerivAt (M.ate mix) 1 (3/2) ∧ HasDerivAt (fun t => M.att t (3/2)) r (3/2) := by
  let b := 8*(1-r)
  exact ⟨model 0 b,reg _ _,pt _ _,strong _,sameLaw _ _ _ _,
    (averageDerivative _ _ _).congr_deriv (by norm_num),
    (groupDerivative 0 b (3/2)).congr_deriv (by unfold b; ring)⟩

end Example

end
end CausalEconometrics.ContinuousDiD
