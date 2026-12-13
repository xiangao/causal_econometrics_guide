import ProfileInference.BackdoorModel
import ProfileInference.BackdoorRate

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Obs} {R : ℕ → ℕ → Ω → ℕ}

theorem Model.expansion (h : Model P (U 0)) :
    Expansion P U aipw oracle grad envelope := by
  obtain ⟨m,g,b⟩ := h.moments
  exact ⟨scoreMeas,oracleMeas,gradMeas,envMeas,m,g,b,h.orthogonal,CausalEconometrics.Backdoor.quadratic⟩

/-- Chapter 23 backdoor example, assuming measurable coefficient refits
with errors o_p(n^(-1/4)) under ordinary row resampling. -/
theorem backdoor500 (h : Seeds P U) (r : Indices P R) (m : Model P (U 0))
    {d : ℕ → World Ω 500 → Fin 500 → Coef} (fit : Accuracy P d) :
    Intervals500 (repeated P 500) 2 (fittedDraw R U aipw d)
      (gaussianReal 0 ((1 + exp (1/2))/2).toNNReal) := by
  have e := m.expansion (U := U)
  have pos : Var[fun w => oracle (U 0 w); P].toNNReal ≠ 0 := by
    rw [m.var]
    exact (Real.toNNReal_pos.mpr (by positivity)).ne'
  have law := oracle500 h r oracleMeas e.third pos (e.measurable h r fit.meas)
    (e.close h r fit)
  rw [m.center,m.var] at law
  exact law

end
end CausalEconometrics.Backdoor
