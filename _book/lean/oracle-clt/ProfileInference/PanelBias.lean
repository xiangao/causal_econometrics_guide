import ProfileInference.PanelRaw

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

def treated (x τ : ℝ) :=
  (∫ f, propensity f * (alpha f+x+τ) ∂givenX ν) / share ν

def control (x : ℝ) :=
  (∫ f, (1-propensity f)*(alpha f+x) ∂givenX ν) / (1-share ν)

def bias := selection ν / (share ν*(1-share ν))

theorem treatedMean (x τ : ℝ) :
    treated ν x τ = x + τ + selection ν/share ν := by
  have e (f) : propensity f * (alpha f+x+τ) =
      alpha f*propensity f + propensity f*(x+τ) := by ring
  unfold treated
  simp_rw [e]
  rw [integral_add (selectionInt ν) ((probInt ν).mul_const _),integral_mul_const]
  change (selection ν + share ν * (x+τ))/share ν = _
  rw [add_div,mul_div_cancel_left₀ _ (shareBounds ν).1.ne']
  ring

theorem controlMean (x : ℝ) : control ν x = x - selection ν/(1-share ν) := by
  have e (f) : (1-propensity f)*(alpha f+x) =
      (alpha f - alpha f*propensity f) + (1-propensity f)*x := by ring
  have i := alphaInt ν
  have j := selectionInt ν
  have h := (integrable_const (1:ℝ)).sub (probInt ν)
  unfold control
  simp_rw [e]
  erw [integral_add (i.sub j) (h.mul_const _),integral_sub i j,integral_mul_const,
    integral_sub (integrable_const _) (probInt ν),alphaMean,integral_const,
    probReal_univ,one_smul]
  change (0 - selection ν + (1-share ν)*x)/(1-share ν) = _
  rw [add_div,mul_div_cancel_left₀ _ (sub_pos.mpr (shareBounds ν).2).ne']
  ring

/-- Conditional on the measured covariate, conditioning on treatment
also selects on the omitted Gaussian intercept. -/
theorem rawContrast (x τ : ℝ) :
    treated ν x τ - control ν x = τ + bias ν := by
  rw [treatedMean,controlMean,bias]
  have lo := (shareBounds ν).1
  have hi := sub_pos.mpr (shareBounds ν).2
  field_simp
  ring

theorem upward (x : ℝ) : 1/2+x < treated ν x (1/2+x) - control ν x := by
  rw [rawContrast]
  exact lt_add_of_pos_right _ (div_pos (selectionPos ν)
    (mul_pos (shareBounds ν).1 (sub_pos.mpr (shareBounds ν).2)))

end
end CausalEconometrics.Panel
