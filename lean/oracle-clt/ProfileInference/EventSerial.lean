import ProfileInference.EventStatic

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

variable {I S : Type} [Fintype I] [Fintype S]

theorem centered (p : S → ℝ) (u : S → I → ℝ) (w : I → ℝ)
    (h : ∀ i, ∑ s, p s * u s i = 0) :
    ∑ s, p s * innerRow w (u s) = 0 := by
  simp only [innerRow,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by
    simp_rw [mul_left_comm (p _) (w i),← mul_sum,h,mul_zero]

def moment (p : S → ℝ) (u : S → I → ℝ) (i j : I) :=
  ∑ s, p s * u s i * u s j

theorem exactVariance (p : S → ℝ) (u : S → I → ℝ) (w : I → ℝ) :
    ∑ s, p s * (innerRow w (u s))^2 =
      ∑ i, ∑ j, w i * w j * moment p u i j := by
  simp only [innerRow,sq,sum_mul_sum]
  simp only [mul_sum,moment]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring

variable {G : Type} [DecidableEq G]

def withinMass (g : I → G) (w : I → ℝ) :=
  ∑ i, ∑ j, if g i = g j then |w i| * |w j| else 0

theorem massByUnit [Fintype G] (g : I → G) (w : I → ℝ) :
    withinMass g w = ∑ a, (∑ i, if g i = a then |w i| else 0)^2 := by
  simp only [withinMass,sq,sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    simp [ite_mul,mul_ite,eq_comm]

theorem varianceBound (g : I → G) (p : S → ℝ) (u : S → I → ℝ) (w : I → ℝ)
    (M : ℝ) (h : ∀ i j, |moment p u i j| ≤ M)
    (hc : ∀ i j, g i ≠ g j → moment p u i j = 0) :
    ∑ s, p s * (innerRow w (u s))^2 ≤ withinMass g w * M := by
  rw [exactVariance,withinMass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases e : g i = g j
  · rw [ite_eq_left e]
    exact (le_abs_self _).trans (by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (h i j) (by positivity))
  · simp [e,hc i j e]

def tailMass (p z : S → ℝ) (ε : ℝ) :=
  ∑ s, if ε ≤ |z s| then p s else 0

theorem tailBound (p z : S → ℝ) (hp : ∀ s, 0 ≤ p s) {ε : ℝ} (he : 0 < ε) :
    tailMass p z ε ≤ (∑ s, p s * z s ^ 2) / ε^2 := by
  rw [le_div_iff₀ (by positivity),tailMass,sum_mul]
  refine sum_le_sum fun s _ => ?_
  split
  · next h =>
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (z s)]) (hp s)
  · rw [zero_mul]
    exact mul_nonneg (hp s) (sq_nonneg _)

end
end CausalEconometrics.DynamicDID
