import ProfileInference.GFormulaBias
import ProfileInference.CountIVMean

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A p R D : Ω → ℝ}

theorem weightedResidual (g : G ≤ m) (ia : Integrable A P)
    (assign : P[A | G] =ᵐ[P] p) (obs : Measurable[G] R)
    (prod : Integrable (R*A) P) :
    Integrable (fun ω => R ω*(A ω-p ω)) P ∧
    (∫ ω, R ω*(A ω-p ω) ∂P) = 0 := by
  have eq := (condExp_mul_of_stronglyMeasurable_left obs.stronglyMeasurable prod ia).trans
    (EventuallyEq.rfl.mul assign)
  have ip := integrable_condExp.congr eq
  simp_rw [mul_sub]
  refine ⟨prod.sub ip,?_⟩
  erw [integral_sub prod ip,CountIV.weighted g ia obs prod assign,sub_self]

theorem residualFloor (g : G ≤ m) (ia : Integrable A P)
    (assign : P[A | G] =ᵐ[P] p) (binary : ∀ᵐ ω ∂P, A ω = 0 ∨ A ω = 1)
    (obs : Measurable[G] D)
    (prod : Integrable ((fun ω => 1-2*D ω)*A) P)
    (ir : Integrable (fun ω => (A ω-D ω)^2) P)
    (ip : Integrable (fun ω => p ω*(1-p ω)) P) :
    (∫ ω, p ω*(1-p ω) ∂P) ≤ ∫ ω, (A ω-D ω)^2 ∂P := by
  obtain ⟨i,h⟩ := weightedResidual g ia assign
    (show Measurable[G] (fun ω => 1-2*D ω) by fun_prop) prod
  conv_rhs => rw [← sub_zero (∫ _, _ ∂P),← h,← integral_sub ir i]
  apply integral_mono_ae ip (ir.sub i)
  filter_upwards [binary] with ω b
  simp only [Pi.sub_apply]
  rcases b with b|b <;> rw [b] <;> nlinarith [sq_nonneg (p ω - D ω)]

/-- Subtract a reference function orthogonal to the multiplier. For
R this is the propensity at V+1/2. For V it is the propensity at X/2+A. -/
theorem shiftMoment (g : G ≤ m) (ia : Integrable A P)
    (assign : P[A | G] =ᵐ[P] p) (obs : Measurable[G] R)
    (prod : Integrable (R*A) P) (base : Integrable (R*D) P)
    (zero : (∫ ω, R ω*D ω ∂P) = 0) :
    (∫ ω, R ω*A ω ∂P) = ∫ ω, R ω*(p ω-D ω) ∂P := by
  have eq := (condExp_mul_of_stronglyMeasurable_left obs.stronglyMeasurable prod ia).trans
    (EventuallyEq.rfl.mul assign)
  simp_rw [mul_sub]
  erw [integral_sub (integrable_condExp.congr eq) base,zero,sub_zero]
  exact CountIV.weighted g ia obs prod assign

end
end CausalEconometrics.GFormula
