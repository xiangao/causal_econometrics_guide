import ProfileInference.SynthWeights

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

namespace Weights
variable {I T : Type} [Fintype I] [Fintype T]
  {A : T → I → ℝ} {b : T → ℝ} {η : ℝ} {x y : I → ℝ}

theorem floor (hy : Simplex y) {g : I → ℝ} {ν : ℝ} (h : ∀ i, ν ≤ g i) :
    ν ≤ dot g y := by
  calc
    _ = ∑ i, ν * y i := by rw [← mul_sum,hy.2,mul_one]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hy.1 i)

/-- Frank-Wolfe gap for a gradient with the common factor two suppressed. -/
theorem bound (hn : 0 ≤ η) (hy : Simplex y) {ν : ℝ} (h : ∀ i, ν ≤ grad A b η x i) :
    loss A b η x - loss A b η y ≤ 2 * (dot (grad A b η x) x - ν) := by
  rw [difference A b η x y]
  linarith [floor hy h,nonneg (fitted A (y-x)),mul_nonneg hn (nonneg (y-x))]

structure Certificate (A : T → I → ℝ) (b : T → ℝ) (η : ℝ) (x : I → ℝ) (ν : ℝ) : Prop where
  feasible : Simplex x
  lower : ∀ i, ν ≤ grad A b η x i
  active : ∀ i, x i * (grad A b η x i - ν) = 0

variable {ν : ℝ}

theorem Certificate.level (h : Certificate A b η x ν) : dot (grad A b η x) x = ν := by
  calc
    _ = ∑ i, ν * x i := sum_congr rfl fun i _ => by linarith [h.active i]
    _ = ν := by rw [← mul_sum,h.feasible.2,mul_one]

theorem Certificate.margin (h : Certificate A b η x ν) (hy : Simplex y) :
    loss A b η x + η * sse (y-x) ≤ loss A b η y := by
  rw [difference A b η x y,h.level]
  linarith [floor hy h.lower,nonneg (fitted A (y-x))]

theorem Certificate.unique (h : Certificate A b η x ν) (hp : 0 < η) (hy : Simplex y) :
    loss A b η y ≤ loss A b η x ↔ y = x := by
  constructor
  · intro hl
    by_contra ne
    exact (not_lt_of_ge ((h.margin hy).trans hl)) (lt_add_of_pos_right _
      (mul_pos hp (positive ne)))
  · rintro rfl
    exact le_rfl

/-- The segment from a feasible weight vector to any simplex vertex is feasible. -/
theorem segment (hx : Simplex x) (hy : Simplex y) (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    Simplex (x + a • (y-x)) := by
  constructor
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (hx.1 i),mul_nonneg ha (hy.1 i)]
  · simp [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
      sum_sub_distrib,hx.2,hy.2]
end Weights

end
end CausalEconometrics.Synthetic
