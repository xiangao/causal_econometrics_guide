import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {M : Ω → ℝ}

/-- All coefficients may depend on baseline and on both fixed actions.
The linear coefficient can include an interaction with the later action. -/
theorem affine (a b : ℝ) (i : Integrable M P) :
    (∫ ω, a + b*M ω ∂P) = a + b*(∫ ω, M ω ∂P) := by
  rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul]
  simp

theorem quadratic (a b c : ℝ) (i : MemLp M 2 P) :
    let u := ∫ ω, M ω ∂P
    (∫ ω, a + b*M ω + c*(M ω)^2 ∂P) - (a+b*u+c*u^2) = c * Var[M; P] := by
  dsimp
  have j := i.integrable (by norm_num)
  erw [integral_add ((integrable_const a).add (j.const_mul b))
    (i.integrable_sq.const_mul _),affine a b j,integral_const_mul,variance_eq_sub i]
  simp only [Pi.pow_apply]
  ring

theorem binary (p b : ℝ) (f : ℝ → ℝ) :
    (1-p)*(b+f 0) + p*(b+f 1) = b+f 0 + (f 1-f 0)*p := by ring

theorem interaction (a b c d : ℝ) (i : Integrable M P) :
    (∫ ω, a + b*M ω + c*d*M ω ∂P) =
      a + b*(∫ ω, M ω ∂P) + c*d*(∫ ω, M ω ∂P) := by
  simp_rw [show ∀ z : ℝ, a+b*z+c*d*z = a+(b+c*d)*z from fun z => by ring]
  exact affine _ _ i

/-- A common quadratic term can change both means yet cancel from
a comparison when both intermediate variances are the same. -/
theorem gap (c d v w m n a b : ℝ) (left : m-a = c*v) (right : n-b = d*w) :
    (m-n)-(a-b) = c*v-d*w := by linarith

theorem book (x k l g a b d z t u : ℝ) :
    let outcome := fun i j m => k + g*x + a*i + b*j + d*m
    let mediator := fun i => z + t*x + l*i
    outcome 1 1 (mediator 1+u) - outcome 0 0 (mediator 0+u) = a+b+d*l ∧
    outcome 1 0 (mediator 1+u) - outcome 0 0 (mediator 0+u) = a+d*l := by
  dsimp
  constructor <;> ring

end
end CausalEconometrics.GFormula
