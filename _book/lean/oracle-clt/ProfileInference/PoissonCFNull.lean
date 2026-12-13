import ProfileInference.PoissonCFMean

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y I v : Ω → ℝ}

/-- At the conditional-mean null every fixed observable residual gives
zero expected score, regardless of the fitted first-stage function. -/
theorem score (sub : G ≤ m) (y : Integrable Y P)
    (h : P[Y | G] =ᵐ[P] exp ∘ I) (obs : Measurable[G] v) (p : Integrable (Y*v) P) :
    (∫ ω, (Y ω - exp (I ω))*v ω ∂P) = 0 := by
  have e : P[Y*v | G] =ᵐ[P] (exp ∘ I)*v :=
    (condExp_mul_of_stronglyMeasurable_right obs.stronglyMeasurable p y).trans
      (h.mul EventuallyEq.rfl)
  simp_rw [sub_mul]
  change (∫ ω, ((Y*v)-(exp ∘ I)*v) ω ∂P) = 0
  rw [integral_sub' p (integrable_condExp.congr e),← integral_congr_ae e,
    integral_condExp sub,sub_self]

/-- Z and V are independent signs, D = Z + V. The structural error
takes values ±log 2 when Z=1 and is zero when Z=-1. -/
def shock (z : ℝ) := (1+z)/2 * log 2
def shift := log (5/4)/2

theorem zeroProjection (z v : ℝ) :
    (shock z + -shock z)/2 = 0 ∧ (v*shock z + v*(-shock z))/2 = 0 := by
  constructor <;> ring

theorem correctionTerm (z : ℝ) (hz : z = -1 ∨ z = 1) :
    (exp (shock z) + exp (-shock z))/2 = exp (shift*(1+z)) := by
  rcases hz with rfl|rfl
  · norm_num [shock]
  · norm_num [shock,shift,exp_neg,exp_log]

theorem wrongSlope (z v α : ℝ) (hz : z = -1 ∨ z = 1) :
    (exp (α*(z+v)+shock z) + exp (α*(z+v)-shock z))/2 =
    exp (shift + (α+shift)*(z+v) + (-shift)*v) ∧ -shift ≠ 0 := by
  constructor
  · rw [sub_eq_add_neg,exp_add (α*(z+v)),exp_add (α*(z+v)),← mul_add,mul_div_assoc,
      correctionTerm z hz,← exp_add]
    congr 1
    ring
  · exact neg_ne_zero.mpr (div_ne_zero (log_pos (by norm_num : (1:ℝ)<5/4)).ne'
      (by norm_num))

end
end CausalEconometrics.PoissonCF
