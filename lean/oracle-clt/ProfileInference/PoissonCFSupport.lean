import ProfileInference.PoissonCFBinary

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real

def multiplier (r p : ℝ) := arm p p (fun v => exp (r*v))

theorem form (r p : ℝ) :
    multiplier r p = exp (-(r*p)) * (1-p + p*exp r) := by
  have h : r*(1-p) = -(r*p) + r := by ring
  rw [multiplier,arm,mul_neg,h,exp_add]
  ring

/-- A common exponential moment for the structural confounder and
a constant residual multiplier cannot both hold at these three propensities
unless the residual coefficient vanishes. -/
theorem three (r : ℝ) :
    multiplier r (1/2)^2 - multiplier r (1/4)*multiplier r (3/4) =
      exp (-r)*(exp r - 1)^2/16 := by
  simp only [form,mul_pow]
  rw [sq (exp _),← exp_add,show -(r*(1/2)) + -(r*(1/2)) = -r by ring,
    mul_mul_mul_comm (exp _) _ (exp _) _,← exp_add,
    show -(r*(1/4)) + -(r*(3/4)) = -r by ring]
  ring

theorem obstruction {r a b : ℝ} (pos : 0 < a)
    (h : ∀ p ∈ ({1/4,1/2,3/4} : Set ℝ), a * multiplier r p = b) : r = 0 := by
  have e : ∀ p ∈ ({1/4,1/2,3/4} : Set ℝ), multiplier r p = b/a := by
    intro p hp
    rw [eq_div_iff pos.ne',mul_comm,h p hp]
  have t := three r
  rw [e _ (by simp),e (1/4) (by simp),e (3/4) (by simp),sq,sub_self] at t
  have v : exp r = 1 := by
    have z : exp (-r)*(exp r - 1)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp z).resolve_left (exp_pos _).ne'))
  exact exp_injective (v.trans exp_zero.symm)

theorem sameVariance :
    (1/4:ℝ)*(1-1/4) = 3/4*(1-3/4) ∧
    ¬ (∀ f, arm (1/4) (1/4) f = arm (3/4) (3/4) f) := by
  rw [overlap (by norm_num) (by norm_num)]
  norm_num

end
end CausalEconometrics.PoissonCF
