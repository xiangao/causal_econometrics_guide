import ProfileInference.PoissonCFGaussian

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : Ω → ℝ}
  (he : HasLaw E (gaussianReal 0 1) P)
include he

theorem symmetry (f : ℝ → ℝ) (mf : Measurable f) :
    (∫ ω, f (E ω) ∂P) = ∫ ω, f (-E ω) ∂P := by
  have neg : HasLaw (-E) (gaussianReal 0 1) P := by simpa using gaussianReal_neg he
  exact (he.integral_comp mf.aestronglyMeasurable).trans
    (neg.integral_comp mf.aestronglyMeasurable).symm

theorem orthogonal (f : ℝ → ℝ) (mf : Measurable f) :
    (∫ ω, E ω * f (cosh (E ω)) ∂P) = 0 := by
  have t := symmetry he (fun x => x * f (cosh x))
    (measurable_id.mul (mf.comp continuous_cosh.measurable))
  simp only [cosh_neg,neg_mul,integral_neg] at t
  linarith

/-- Test functions of Z identify the conditional exponential moment Z. -/
theorem tilted (f : ℝ → ℝ) (mf : Measurable f)
    (pos : Integrable (fun ω => exp (E ω) * f (cosh (E ω))) P)
    (neg : Integrable (fun ω => exp (-E ω) * f (cosh (E ω))) P) :
    (∫ ω, exp (E ω)*f (cosh (E ω)) ∂P) =
    (∫ ω, cosh (E ω)*f (cosh (E ω)) ∂P) := by
  have t := symmetry he (fun x => exp x * f (cosh x))
    (measurable_exp.mul (mf.comp continuous_cosh.measurable))
  simp only [cosh_neg] at t
  have cell (x : ℝ) : cosh x * f (cosh x) =
      (exp x * f (cosh x) + exp (-x) * f (cosh x))/2 := by
    rw [← add_mul,cosh_eq]
    ring
  conv_rhs => simp only [cell]
  rw [integral_div,integral_add pos neg,← t]
  ring

end
end CausalEconometrics.PoissonCF
