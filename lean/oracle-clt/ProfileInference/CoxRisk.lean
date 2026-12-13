import ProfileInference.KMBound

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

/-- The nonnegative base mass can include an Efron fraction. -/
def total (n : ℕ) (w : ℕ → ℝ) := ∑ i ∈ range n, w i
def moment (n : ℕ) (w v : ℕ → ℝ) := total n (fun i => w i * v i)
def center (n : ℕ) (w v : ℕ → ℝ) := moment n w v / total n w
def scatter (n : ℕ) (w v : ℕ → ℝ) :=
  center n w (fun i => (v i - center n w v)^2)

variable {n : ℕ} {w : ℕ → ℝ}

theorem dispersion (v : ℕ → ℝ) (a : 0 < total n w) :
    scatter n w v = center n w (fun i => v i ^ 2) - (center n w v)^2 := by
  have e (i) : w i * (v i - center n w v)^2 =
      w i * v i ^ 2 - 2 * center n w v * (w i * v i) + (center n w v)^2 * w i := by ring
  unfold scatter center moment total
  simp_rw [show ∀ i, w i * (v i - (∑ j ∈ range n, w j*v j)/(∑ j ∈ range n, w j))^2 = _
    from e]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
  unfold center moment total
  unfold total at a
  field_simp
  ring

theorem positiveInfo (v : ℕ → ℝ) (p : ∀ i < n, 0 ≤ w i) (a : 0 < total n w) :
    0 ≤ scatter n w v :=
  div_nonneg (sum_nonneg (fun i hi => mul_nonneg (p i (mem_range.mp hi)) (sq_nonneg _))) a.le

theorem flat {v : ℕ → ℝ} (p : ∀ i < n, 0 ≤ w i) (a : 0 < total n w) :
    scatter n w v = 0 ↔ ∀ i < n, 0 < w i → v i = center n w v := by
  rw [scatter,center,div_eq_zero_iff,or_iff_left a.ne',moment,total,
    sum_eq_zero_iff_of_nonneg (fun i hi => mul_nonneg (p i (mem_range.mp hi)) (sq_nonneg _))]
  constructor
  · intro h i hi l
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (h i (mem_range.mpr hi))).resolve_left l.ne'))
  intro h i hi
  rcases (p i (mem_range.mp hi)).eq_or_lt with e|e
  · rw [← e,zero_mul]
  rw [h i (mem_range.mp hi) e,sub_self];ring

def shift (w v : ℕ → ℝ) (t : ℝ) (i : ℕ) := w i * exp (t*v i)

theorem shiftPos {v : ℕ → ℝ} (p : ∀ i < n, 0 ≤ w i) (a : 0 < total n w) (t : ℝ) :
    0 < total n (shift w v t) := by
  have ex : ∃ i ∈ range n, 0 < w i := by
    by_contra! h
    exact a.not_ge (sum_nonpos h)
  obtain ⟨i,h,l⟩ := ex
  exact sum_pos' (fun j hj => mul_nonneg (p j (mem_range.mp hj)) (exp_pos _).le)
    ⟨i,h,mul_pos l (exp_pos _)⟩

end
end CausalEconometrics.Cox
