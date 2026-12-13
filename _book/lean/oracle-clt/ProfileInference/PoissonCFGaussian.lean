import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E V : Ω → ℝ} (he : HasLaw E (gaussianReal 0 1) P)

include he

omit [IsProbabilityMeasure P] in
theorem mg (t : ℝ) : (∫ ω, exp (t * E ω) ∂P) = exp (t^2 / 2) := by
  simpa [mgf] using mgf_gaussianReal he t

omit [IsProbabilityMeasure P] in
theorem finiteMG (t : ℝ) : Integrable (fun ω => exp (t * E ω)) P :=
  he.integrable_comp (integrable_exp_mul_gaussianReal t)

omit [IsProbabilityMeasure P] in
theorem normalMean : (∫ ω, exp (E ω) ∂P) = exp (1/2) := by
  simpa using mg he 1

omit [IsProbabilityMeasure P] in
theorem coshMean : (∫ ω, cosh (E ω) ∂P) = exp (1/2) := by
  have pos : Integrable (fun ω => exp (E ω)) P := by simpa using finiteMG he 1
  have neg : Integrable (fun ω => exp (-E ω)) P := by simpa using finiteMG he (-1)
  have t : (∫ ω, exp (-E ω) ∂P) = exp (1/2) := by simpa using mg he (-1)
  simp_rw [cosh_eq]
  rw [integral_div,integral_add pos neg,normalMean he,t]
  ring

theorem nonlinearCov :
    (∫ ω, exp (E ω) * cosh (E ω) ∂P) -
    (∫ ω, exp (E ω) ∂P)*(∫ ω, cosh (E ω) ∂P) = (exp 1 - 1)^2/2 := by
  have cell (x : ℝ) : exp x * cosh x = (exp (2*x) + 1)/2 := by
    rw [cosh_eq,← mul_div_assoc,mul_add,← exp_add,← exp_add,add_neg_cancel,exp_zero,two_mul]
  simp_rw [cell]
  rw [integral_div,integral_add (finiteMG he 2) (integrable_const _),mg he,normalMean he,
    coshMean he,← exp_add,show (1/2+1/2:ℝ) = 1 by norm_num,
    show (2^2/2:ℝ) = 1+1 by norm_num,exp_add]
  simp
  ring

/-- Choose C = E, Z = cosh E and D = Z + V. Even joint Gaussianity
of C and V plus independence of V and Z misses the dependence of E on Z. -/
theorem gaussianGap (hv : HasLaw V (gaussianReal 0 1) P) (ind : E ⟂ᵢ[P] V) :
    HasGaussianLaw (fun ω => (E ω,V ω)) P ∧
    V ⟂ᵢ[P] (cosh ∘ E) ∧ ¬ E ⟂ᵢ[P] (fun ω => (cosh (E ω),V ω)) := by
  have mc : Measurable cosh := continuous_cosh.measurable
  refine ⟨ind.hasGaussianLaw he.hasGaussianLaw hv.hasGaussianLaw,
    ind.symm.comp measurable_id mc,?_⟩
  intro h
  have k : (exp ∘ E) ⟂ᵢ[P] (cosh ∘ E) := h.comp measurable_exp measurable_fst
  have z := k.integral_mul_eq_mul_integral
    (measurable_exp.comp_aemeasurable he.aemeasurable).aestronglyMeasurable
    (mc.comp_aemeasurable he.aemeasurable).aestronglyMeasurable
  have t := nonlinearCov he
  simp only [Pi.mul_apply,Function.comp_apply] at z
  rw [z,sub_self] at t
  have h1 := exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1)
  rw [exp_zero] at h1
  exact (ne_of_gt (by positivity : 0 < (exp 1 - 1)^2/2)) t.symm

end
end CausalEconometrics.PoissonCF
