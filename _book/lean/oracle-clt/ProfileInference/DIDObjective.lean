import OracleCLT

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

abbrev Panel (I : Type) := ℕ → I → ℝ
variable {I : Type} [Fintype I]

def applyRow (w : I → ℝ) (y : Panel I) (t : ℕ) := ∑ i, w i * y t i

def pair (N : ℕ) (u v : Panel I) :=
  ∑ t ∈ range N, applyRow (u t) v t

def loss (N : ℕ) (y fit : Panel I) := pair N (y-fit) (y-fit)

theorem lineLoss (N : ℕ) (y fit z : Panel I) (a : ℝ) :
    loss N y (fit + a • z) =
      loss N y fit + a^2 * pair N z z - 2*a * pair N z (y-fit) := by
  simp only [loss,pair,applyRow,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

theorem quadratic (c b : ℝ) (h : ∀ a : ℝ, 0 ≤ a^2*c - 2*a*b) : b = 0 := by
  by_contra e
  have hp : 0 < |c| + 1 := by positivity
  have hi := h (b / (|c| + 1))
  field_simp at hi
  have := mul_pos (sq_pos_of_ne_zero e) (show 0 < 2*(|c|+1)-c by
    linarith [le_abs_self c,abs_nonneg c])
  linarith

/-- A direction along which a least-squares fit can be perturbed
has zero inner product with the fitted residuals. -/
theorem score (N : ℕ) (y fit z : Panel I)
    (h : ∀ a : ℝ, loss N y fit ≤ loss N y (fit + a • z)) :
    pair N z (y-fit) = 0 := by
  apply quadratic (pair N z z)
  intro a
  have l := h a
  rw [lineLoss] at l
  linarith

theorem lossDifference (N : ℕ) (y fit z : Panel I) (h : pair N z (y-fit) = 0) :
    loss N y (fit + z) - loss N y fit = ∑ t ∈ range N, ∑ i, (z t i)^2 := by
  have e := lineLoss N y fit z 1
  rw [h] at e
  simpa [pair,applyRow,sq,sub_eq_iff_eq_add,add_comm] using e

end
end CausalEconometrics.ETWFE
