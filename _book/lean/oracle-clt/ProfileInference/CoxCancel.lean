import ProfileInference.CoxVisible

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Timeline
variable {J : Type} {n i j k : ℕ} {z : Path J} {t : ℝ}
variable [Fintype J] {b d : J → ℝ}

theorem nonneg (b : J → ℝ) (z : Path J) (t : ℝ) (i : ℕ) :
    0 ≤ weight b z t i := by unfold weight;split <;> positivity

theorem cancel (n : ℕ) (b d : J → ℝ) (k : ℕ) (f : Past J → ℝ) (z : Path J) (t : ℝ) :
    ∑ i ∈ range n, weight b z t i * payment n b d k f z t i = 0 := by
  let w := weight b z t
  have p : 0 ≤ total n w := sum_nonneg fun _ _ => nonneg _ _ _ _
  rcases p.eq_or_lt with q|q
  · have e := (sum_eq_zero_iff_of_nonneg (s := range n)
      (f := w) (fun i _ => nonneg _ _ _ _)).mp q.symm
    exact sum_eq_zero fun i hi => by rw [show weight b z t i = 0 from e i hi,zero_mul]
  have e : ∑ i ∈ range n, w i * diff n b d z t i = 0 := by
    simp only [diff,mul_sub,sum_sub_distrib,← sum_mul]
    change moment n w (point d z) - total n w * (moment n w (point d z)/total n w) = 0
    rw [mul_div_cancel₀ _ q.ne',sub_self]
  simp only [payment,← mul_div_assoc,mul_left_comm (weight b z t _) (test _ _ _ _ _ _ _),
    ← sum_div,← mul_sum]
  change test n b d k f z t * (∑ i ∈ range n, w i * diff n b d z t i) / _ = _
  rw [e];ring

theorem centerSize (n : ℕ) (b d : J → ℝ) (z : Path J) (t : ℝ) {M : ℝ}
    (m : 0 ≤ M) (l : ∀ i < n, |point d z i| ≤ M) :
    |center n (weight b z t) (point d z)| ≤ M := by
  let w := weight b z t
  have p : 0 ≤ total n w := sum_nonneg fun _ _ => nonneg _ _ _ _
  rw [center,abs_div,abs_of_nonneg p]
  rcases p.eq_or_lt with q|q
  · rw [← q,div_zero];exact m
  rw [div_le_iff₀ q]
  unfold moment total
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (nonneg _ _ _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (l i (mem_range.mp hi)) (nonneg _ _ _ _)

theorem termBound (b d : J → ℝ) (z : Path J) (p : i < n) {M : ℝ}
    (m : 0 ≤ M) (l : ∀ i < n, |point d z i| ≤ M) :
    |term n b d z i| ≤ 2*M/Real.sqrt n := by
  unfold term
  split
  · rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _),two_mul]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
      (add_le_add (l i p) (centerSize _ _ _ _ _ m l))) (Real.sqrt_nonneg _)
  rw [abs_zero];positivity

def totalSize (n : ℕ) (d : J → ℝ) (z : Path J) :=
  ∑ j ∈ range n, |point d z j|

theorem paymentBound (b d : J → ℝ) (z : Path J) (p : i < n) (t : ℝ) (k : ℕ)
    {f : Past J → ℝ} {M : ℝ} (m : 0 ≤ M) (l : ∀ x, |f x| ≤ M) :
    |payment n b d k f z t i| ≤ M * (2*totalSize n d z / Real.sqrt n) := by
  have s : 0 ≤ totalSize n d z := by unfold totalSize; positivity
  have a (j) (hj : j < n) : |point d z j| ≤ totalSize n d z :=
    single_le_sum (f := fun j => |point d z j|) (fun _ _ => abs_nonneg _) (mem_range.mpr hj)
  rw [payment,abs_mul,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),two_mul]
  apply mul_le_mul _ _ (by positivity) m
  · unfold test;split
    · exact l _
    simpa using m
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add (a i p) (centerSize _ _ _ _ _ s a))) (Real.sqrt_nonneg _)

end Timeline

end
end CausalEconometrics.Cox
