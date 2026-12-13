import OracleCLT

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

namespace Assignment
variable {I : Type} [Fintype I] [Nonempty I]

/-- s includes the entire refit under each assignment. Count all ties. -/
def tail (s : I → ℝ) (i : I) := univ.filter fun j => |s i| ≤ |s j|
def p (s : I → ℝ) (i : I) := ((tail s i).card : ℝ) / Fintype.card I
def reject (s : I → ℝ) (α : ℝ) := univ.filter fun i => p s i ≤ α

theorem positive (s : I → ℝ) (i : I) : 1 / (Fintype.card I : ℝ) ≤ p s i := by
  have hp : 0 < (tail s i).card := card_pos.mpr ⟨i,by simp [tail]⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hp) (by positivity)

omit [Nonempty I] in
/-- Under the sharp null with a uniformly assigned treated label, the
conditional rejection probability is at most alpha for every fixed panel. -/
theorem size (s : I → ℝ) (α : ℝ) (ha : 0 ≤ α) :
    ((reject s α).card : ℝ) / Fintype.card I ≤ α := by
  by_cases h : (reject s α).Nonempty
  · obtain ⟨i,hi,hmin⟩ := exists_min_image (reject s α) (fun j => |s j|) h
    have sub : reject s α ⊆ tail s i := fun j hj =>
      mem_filter.mpr ⟨mem_univ _,hmin j hj⟩
    have e : p s i ≤ α := (mem_filter.mp hi).2
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub)
      (Nat.cast_nonneg _)) e
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa using ha

omit [Nonempty I] in
/-- Dropping the sole treated unit makes the high-group mass zero. -/
theorem deleteSole [DecidableEq I] (w g : I → ℝ) (i : I)
    (h : ∀ j, j ≠ i → g j = 0) :
    ∑ j ∈ univ.erase i, w j * g j = 0 := by
  exact sum_eq_zero fun j hj => by rw [h j (mem_erase.mp hj).1,mul_zero]

end Assignment

end
end CausalEconometrics.Synthetic
