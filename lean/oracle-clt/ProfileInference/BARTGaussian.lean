import ProfileInference.BARTLeaf

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

namespace Leaf
variable (L : Leaf)
def priorVar : NNReal := ⟨L.v,L.pos.le⟩
def postVar : NNReal := ⟨L.variance,L.varPos.le⟩
abbrev prior := gaussianReal 0 L.priorVar
abbrev posterior := gaussianReal L.mean L.postVar
abbrev standard := gaussianReal 0 1

theorem priorPositive : 0 < L.priorVar := L.pos
theorem postPositive : 0 < L.postVar := L.varPos

theorem constantRatio :
    (Real.sqrt (2*Real.pi*L.v))⁻¹ =
      (Real.sqrt L.k)⁻¹ * (Real.sqrt (2*Real.pi*L.variance))⁻¹ := by
  have hk := L.kPos
  rw [← mul_inv,← Real.sqrt_mul hk.le,L.varianceForm]
  congr 2
  field_simp

/-- Exact Bayes identity on the original residual scale. -/
theorem density (x : ℝ) :
    gaussianPDFReal 0 L.priorVar x * L.likelihood x =
      L.factor * gaussianPDFReal L.mean L.postVar x := by
  simp only [gaussianPDFReal_def,show (L.priorVar : ℝ) = L.v from rfl,
    show (L.postVar : ℝ) = L.variance from rfl,sub_zero,likelihood]
  rw [mul_assoc,← Real.exp_add,L.completeSquare,Real.exp_add,L.factorForm,L.constantRatio]
  ring

theorem posteriorIntegral (f : ℝ → ℝ) :
    ∫ x, L.likelihood x * f x ∂L.prior = L.factor * ∫ x, f x ∂L.posterior := by
  rw [integral_gaussianReal_eq_integral_smul L.priorPositive.ne',
    integral_gaussianReal_eq_integral_smul L.postPositive.ne',← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul,← mul_assoc,L.density]

theorem integratedLeaf : (∫ x, L.likelihood x ∂L.prior) = L.factor := by
  simpa using L.posteriorIntegral (fun _ => 1)

def draw (z : ℝ) := L.mean + z / Real.sqrt L.precision

theorem gaussianUpdate : MeasurePreserving L.draw standard L.posterior := by
  have e : L.draw = (fun x => L.mean+x) ∘ (fun x => x / Real.sqrt L.precision) := rfl
  refine ⟨by unfold draw; fun_prop,?_⟩
  rw [e,← Measure.map_map (by fun_prop) (by fun_prop),standard,gaussianReal_map_div_const,
    gaussianReal_map_const_add,zero_div,zero_add,posterior]
  congr 1
  ext
  simp [show (L.postVar : ℝ) = L.variance from rfl,variance,Real.sq_sqrt L.precisionPos.le]

end Leaf

end
end CausalEconometrics.BART
