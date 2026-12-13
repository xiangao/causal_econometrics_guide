import ProfileInference.DIDScore

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

/-- Average of dates 0 through n-1 and a forward change from it. -/
def before (x : ℕ → ℝ) (n : ℕ) := (∑ t ∈ range n, x t) / n
def changeFrom (x : ℕ → ℝ) (n : ℕ) := x n - before x n

theorem nextBefore (x : ℕ → ℝ) {t : ℕ} (ht : 0 < t) :
    before x (t+1) = before x t + changeFrom x t / (t+1 : ℝ) := by
  unfold changeFrom before
  rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
  have : 0 < (t : ℝ) := by exact_mod_cast ht
  field_simp
  ring

/-- Recover the change from a cohort's pre-treatment average using
the current increment and all intervening increments. -/
theorem path (x : ℕ → ℝ) {g t : ℕ} (hg : 0 < g) (ht : g ≤ t) :
    x t - before x g =
      changeFrom x t + ∑ j ∈ Ico g t, changeFrom x j / (j+1 : ℝ) := by
  have e : before x t - before x g =
      ∑ j ∈ Ico g t, changeFrom x j / (j+1 : ℝ) := by
    rw [← sum_Ico_sub (f := before x) ht]
    apply sum_congr rfl
    intro j hj
    rw [nextBefore x (hg.trans_le (mem_Ico.mp hj).1),add_sub_cancel_left]
  rw [← e,changeFrom]
  ring

variable {I : Type} [Fintype I]

theorem splitSeries (w : I → ℝ) (y z : Panel I) (j : ℕ) :
    applyRow w (y-z) j = applyRow w y j - applyRow w z j := by
  simp [applyRow,mul_sub,sum_sub_distrib]

theorem beforeEq {x y : ℕ → ℝ} {t : ℕ} (h : ∀ j < t, x j = y j) :
    before x t = before y t := by
  unfold before
  rw [sum_congr rfl (fun j hj => h j (mem_range.mp hj))]

theorem subtractConst {x y : ℕ → ℝ} {t : ℕ} (ht : 0 < t) {c : ℝ}
    (h : ∀ j < t, x j = y j - c) : before x t = before y t - c := by
  rw [beforeEq (y := fun j => y j - c) h]
  unfold before
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ (by positivity : (t : ℝ) ≠ 0)]

theorem subtractSeries (x y : ℕ → ℝ) (t : ℕ) :
    before (fun j => x j - y j) t = before x t - before y t := by
  simp [before,sum_sub_distrib,sub_div]

theorem scoreChange (w : I → ℝ) (y z : Panel I) (t : ℕ)
    (now : applyRow w (y-z) t = 0) (prior : ∑ j ∈ range t, applyRow w (y-z) j = 0) :
    changeFrom (applyRow w y) t = changeFrom (applyRow w z) t := by
  simp_rw [splitSeries,sum_sub_distrib] at prior
  rw [splitSeries] at now
  rw [changeFrom,changeFrom,before,before,sub_eq_zero.mp now,sub_eq_zero.mp prior]

end
end CausalEconometrics.ETWFE
