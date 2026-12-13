import ProfileInference.CountAggregate

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

open MeasureTheory ProbabilityTheory

theorem gaussianMean (b : ℝ) (v : NNReal) :
    (∫ a, exp (b+a) ∂gaussianReal 0 v) = exp (b + v/2) := by
  have e : (∫ a, exp a ∂gaussianReal 0 v) = exp (v/2) := by
    simpa [mgf] using mgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 v)) 1
  simp_rw [exp_add]
  rw [integral_const_mul,e]

variable {I : Type} [Fintype I]

def meanPath (a : I → ℝ) (b : ℝ) :=
  (∑ i, exp (a i + b)) / Fintype.card I

theorem pathFactor (a : I → ℝ) (b : ℝ) :
    meanPath a b = ((∑ i, exp (a i)) / Fintype.card I) * exp b := by
  simp only [meanPath,exp_add,← sum_mul]
  ring

theorem levelTrends (a c : I → ℝ) (s t : ℝ) :
    (meanPath a t - meanPath a s) - (meanPath c t - meanPath c s) =
      (((∑ i, exp (a i)) / Fintype.card I) - ((∑ i, exp (c i)) / Fintype.card I)) *
        (exp t - exp s) := by
  simp only [pathFactor]
  ring

theorem logTrends [Nonempty I] (a : I → ℝ) (s t : ℝ) :
    log (meanPath a t) - log (meanPath a s) = t-s := by
  simp only [meanPath,Reference.averageExp,log_exp]
  ring

theorem countEffect (w z : I → ℝ) (δ : ℝ) :
    (∑ i, w i * (exp (z i + δ) - exp (z i))) = (∑ i, w i * exp (z i)) * (exp δ - 1) := by
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [exp_add]; ring

theorem countGrowth {δ : ℝ} (hd : 0 < δ) {s t : ℝ} (h : s < t) :
    exp (s+δ) - exp s < exp (t+δ) - exp t := by
  have k := mul_lt_mul_of_pos_right (exp_lt_exp.mpr h)
    (sub_pos.mpr (one_lt_exp_iff.mpr hd))
  rw [exp_add,exp_add t]
  linarith

/-- Even with a common slope, averaging logistic responses does
not in general preserve that slope. The two unit odds are 2 and 1/2. -/
theorem noLogitShift :
    ¬ ∃ a : ℝ, ∀ z : ℝ, logistic (a+z) =
      (logistic (log 2 + z) + logistic (log (1/2) + z))/2 := by
  rintro ⟨a,h⟩
  have eq : a = 0 := by
    apply logisticInc.injective
    have e := h 0
    rw [add_zero,add_zero,add_zero] at e
    rw [e]
    norm_num [logistic,exp_log (by norm_num : (0:ℝ)<2),
      exp_log (by norm_num : (0:ℝ)<1/2)]
  subst a
  have e := h (log 2)
  norm_num [logistic,exp_add,exp_log (by norm_num : (0:ℝ)<2),
    exp_log (by norm_num : (0:ℝ)<1/2)] at e

end
end CausalEconometrics.NonlinearDID
