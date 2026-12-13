import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

/-- Twice the negative log density, dropping the common constant.
p is the mass of a design stratum, s its unnormalized squared error. -/
def score (p v s : ℝ) := p * Real.log v + s / v

theorem varianceGap {p v w : ℝ} (hp : 0 < p) (hv : 0 < v) (hw : 0 < w) :
    score p v (p*v) ≤ score p w (p*v) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hv hw)
  rw [Real.log_div hv.ne' hw.ne'] at h
  unfold score
  rw [mul_div_cancel_right₀ _ hv.ne',mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left h hp.le]

theorem strictVarianceGap {p v w : ℝ} (hp : 0 < p) (hv : 0 < v) (hw : 0 < w)
    (hne : v ≠ w) : score p v (p*v) < score p w (p*v) := by
  have h := Real.log_lt_sub_one_of_pos (div_pos hv hw)
    (fun h => hne ((div_eq_one_iff_eq hw.ne').mp h))
  rw [Real.log_div hv.ne' hw.ne'] at h
  unfold score
  rw [mul_div_cancel_right₀ _ hv.ne',mul_div_assoc]
  linarith [mul_lt_mul_of_pos_left h hp]

theorem scoreMin {p v w s : ℝ} (hp : 0 < p) (hv : 0 < v) (hw : 0 < w)
    (hs : p*v ≤ s) : score p v (p*v) ≤ score p w s :=
  (varianceGap hp hv hw).trans (add_le_add_right (div_le_div_of_nonneg_right hs hw.le) _)

theorem identifies {p v w s : ℝ} (hp : 0 < p) (hv : 0 < v) (hw : 0 < w)
    (hs : p*v ≤ s) (he : score p w s ≤ score p v (p*v)) :
    v = w ∧ s = p*v := by
  have hl : score p w (p*v) ≤ score p w s :=
    add_le_add_right (div_le_div_of_nonneg_right hs hw.le) _
  have e : v = w := by
    by_contra h
    exact (strictVarianceGap hp hv hw h).not_ge (hl.trans he)
  subst w
  refine ⟨rfl, le_antisymm ?_ hs⟩
  exact (div_le_div_iff_of_pos_right hv).mp (le_of_add_le_add_left he)

end
end CausalEconometrics.EventQML
