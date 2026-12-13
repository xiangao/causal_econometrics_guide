import ProfileInference.PoissonCFMean

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

variable {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y I C Z U V A : Ω → ℝ}

def ratio (Y I : Ω → ℝ) := fun ω => Y ω / exp (I ω)

theorem weighted (sub : G ≤ m) (hy : Integrable Y P) (hz : Measurable[G] Z)
    (prod : Integrable (Z*Y) P) (mean : P[Y | G] =ᵐ[P] U) :
    (∫ ω, Z ω * Y ω ∂P) = ∫ ω, Z ω * U ω ∂P := by
  have eq := (condExp_mul_of_stronglyMeasurable_left hz.stronglyMeasurable prod hy).trans
    (EventuallyEq.rfl.mul mean)
  exact (integral_condExp sub).symm.trans (integral_congr_ae eq)

/-- The instrument information G need not reveal the endogenous index.
H contains both and carries the maintained structural conditional mean. -/
theorem divide (sub : G ≤ H) (full : H ≤ m) (obs : Measurable[H] I)
    (hy : Integrable Y P) (hr : Integrable (ratio Y I) P)
    (model : P[Y | H] =ᵐ[P] fun ω => exp (I ω + C ω)) :
    P[ratio Y I | G] =ᵐ[P] P[exp ∘ C | G] := by
  have eq : ratio Y I = Y * (exp ∘ I)⁻¹ := by ext; simp [ratio,div_eq_mul_inv]
  rw [eq] at hr ⊢
  have h := condExp_mul_of_stronglyMeasurable_right
    (measurable_exp.comp obs).inv.stronglyMeasurable hr hy
  refine (condExp_condExp_of_le (μ := P) (f := Y * (exp ∘ I)⁻¹) sub full).symm.trans
    (condExp_congr_ae ?_)
  filter_upwards [h,model] with ω t ht
  rw [t,Pi.mul_apply,ht,exp_add,Pi.inv_apply,Function.comp_apply,Function.comp_apply]
  field_simp

theorem cross (sub : G ≤ H) (full : H ≤ m) (obs : Measurable[H] I)
    (hy : Integrable Y P) (hr : Integrable (ratio Y I) P)
    (model : P[Y | H] =ᵐ[P] fun ω => exp (I ω + C ω))
    (unit : P[exp ∘ C | G] =ᵐ[P] fun _ => 1)
    (hz : Measurable[G] Z) (iz : Integrable Z P) (prod : Integrable (Z * ratio Y I) P) :
    (∫ ω, Z ω * (Y ω * exp (-I ω) - 1) ∂P) = 0 := by
  have h := weighted (sub.trans full) hr hz prod ((divide sub full obs hy hr model).trans unit)
  simp only [mul_one] at h
  simp only [exp_neg,← div_eq_mul_inv,mul_sub,mul_one]
  change (∫ ω, (Z * ratio Y I - Z) ω ∂P) = 0
  rw [integral_sub' prod iz]
  exact sub_eq_zero.mpr h

end
end CausalEconometrics.CountIV
