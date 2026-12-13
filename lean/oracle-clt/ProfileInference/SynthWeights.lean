import OracleCLT

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

namespace Weights
variable {I T : Type} [Fintype I] [Fintype T]

def Simplex (x : I → ℝ) := (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1
def dot (x y : I → ℝ) := ∑ i, x i * y i
def fitted (A : T → I → ℝ) (x : I → ℝ) (t : T) := dot (A t) x
def sse (x : I → ℝ) := ∑ i, x i ^ 2
def loss (A : T → I → ℝ) (b : T → ℝ) (η : ℝ) (x : I → ℝ) :=
  sse (fitted A x - b) + η * sse x
def grad (A : T → I → ℝ) (b : T → ℝ) (η : ℝ) (x : I → ℝ) (i : I) :=
  (∑ t, (fitted A x t - b t) * A t i) + η * x i

theorem nonneg (x : I → ℝ) : 0 ≤ sse x := sum_nonneg fun _ _ => sq_nonneg _

theorem positive {x y : I → ℝ} (ne : x ≠ y) : 0 < sse (x-y) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩

/-- Centering removes an unrestricted intercept in either weight problem. -/
theorem intercept (r : T → ℝ) (a m : ℝ) (hm : ∑ t, (r t - m) = 0) :
    (∑ t, (r t - a)^2) = (∑ t, (r t - m)^2) + Fintype.card T * (a - m)^2 := by
  have e (t : T) : (r t - a)^2 = (r t - m)^2 + (a - m)^2 - 2 * (a-m) * (r t - m) := by ring
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hm
  rw [hm,mul_zero,sub_zero]

variable (A : T → I → ℝ) (b : T → ℝ) (η : ℝ) (x d : I → ℝ)

omit [Fintype T] in
theorem affine (a : ℝ) (t : T) :
    fitted A (x + a • d) t = fitted A x t + a * fitted A d t := by
  simp only [fitted,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem directional :
    dot (grad A b η x) d = dot (fitted A x - b) (fitted A d) + η * dot x d := by
  simp only [dot,grad,add_mul,sum_mul,sum_add_distrib]
  rw [sum_comm]
  simp only [fitted,dot,Pi.sub_apply,mul_sum,mul_assoc]

theorem expand (a : ℝ) :
    sse (x + a • d) = sse x + 2 * a * dot x d + a^2 * sse d := by
  simp only [sse,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem line (a : ℝ) :
    loss A b η (x + a • d) = loss A b η x + 2 * a * dot (grad A b η x) d +
    a^2 * (sse (fitted A d) + η * sse d) := by
  have e : fitted A (x + a • d) - b = fitted A x - b + a • fitted A d := by
    ext t
    simp [affine]; ring
  unfold loss
  rw [e,expand,expand,directional]
  ring

theorem difference (y : I → ℝ) :
    loss A b η y = loss A b η x + 2 * (dot (grad A b η x) y - dot (grad A b η x) x) +
      (sse (fitted A (y-x)) + η * sse (y-x)) := by
  have e (g : I → ℝ) : dot g (y-x) = dot g y - dot g x := by
    simp [dot,mul_sub,sum_sub_distrib]
  have h := line A b η x (y-x) 1
  rw [one_smul,add_sub_cancel,e,one_pow,one_mul,mul_one] at h
  exact h
end Weights

end
end CausalEconometrics.Synthetic
