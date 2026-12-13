import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

/-- d is the total event weight at a distinct observed time, r is
the risk weight just before that time. -/
def survival (times : Finset ℝ) (d r : ℝ → ℝ) :=
  ∏ t ∈ times, (1-d t/r t)

def remaining (times : Finset ℝ) (d G : ℝ → ℝ) :=
  1 - ∑ t ∈ times, d t/G t

theorem convex {p a b ε : ℝ} (h : 0 ≤ p) (k : p ≤ 1) (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
    |(1-p)*a+p*b| ≤ ε := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonneg h]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr k),mul_le_mul_of_nonneg_left hb h]

/-- The discrepancy with cumulative inverse-censoring weighted events
is updated by a convex combination, even at the last observed event. -/
theorem update {d r G S B : ℝ} (h : 0 ≤ d) (k : d ≤ r) :
    (1-d/r)*S - (B-d/G) = (1-d/r)*(S-B) + (d/r)*(r/G-B) := by
  by_cases hr : r = 0
  · have : d = 0 := by linarith
    simp [this]
  have e : d/r*(r/G) = d/G := by rw [← mul_div_assoc,div_mul_cancel₀ _ hr]
  rw [mul_sub (d/r),e]; ring

theorem stability (times : Finset ℝ) (d r G : ℝ → ℝ) {ε : ℝ} (p : 0 ≤ ε)
    (risk : ∀ t ∈ times, 0 ≤ d t ∧ d t ≤ r t)
    (gap : ∀ t ∈ times, |r t/G t - remaining (times.filter (· < t)) d G| ≤ ε) :
    |survival times d r - remaining times d G| ≤ ε := by
  induction times using Finset.induction_on_max with
  | empty => simpa [survival,remaining] using p
  | insert t v lt ih =>
    have ne : t ∉ v := fun h => (lt t h).false
    have ht := risk t (mem_insert_self _ _)
    have le : d t/r t ≤ 1 := by
      by_cases h : 0 < r t
      · exact (div_le_one h).mpr ht.2
      have : r t = 0 := by linarith
      simp [this]
    have pref : (insert t v).filter (· < t) = v := by
      rw [filter_insert,ite_eq_right (lt_irrefl t),filter_eq_self]
      exact lt
    have tail := gap t (mem_insert_self _ _)
    rw [pref] at tail
    have prev := ih (fun x hx => risk x (mem_insert_of_mem hx)) (by
      intro x hx
      have e := gap x (mem_insert_of_mem hx)
      rw [filter_insert,ite_eq_right (lt x hx).not_gt] at e
      exact e)
    rw [show survival (insert t v) d r = (1-d t/r t)*survival v d r by
          unfold survival; rw [prod_insert ne],
        show remaining (insert t v) d G = remaining v d G - d t/G t by
          unfold remaining; rw [sum_insert ne]; ring,update ht.1 ht.2]
    exact convex (div_nonneg ht.1 (ht.1.trans ht.2)) le prev tail

end
end CausalEconometrics.KM
