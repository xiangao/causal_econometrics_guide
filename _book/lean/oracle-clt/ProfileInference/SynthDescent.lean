import ProfileInference.SynthStep

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

namespace Weights
variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq I]
  {A : T → I → ℝ} {b : T → ℝ} {η : ℝ} {x y : I → ℝ}

def vertex (j : I) (i : I) : ℝ := if i = j then 1 else 0

theorem feasibleVertex (j : I) : Simplex (vertex j) := by
  constructor
  · intro i
    unfold vertex
    split <;> norm_num
  · simp [vertex]

theorem minVertex {g : I → ℝ} {j : I} (hj : ∀ i, g j ≤ g i) (hy : Simplex y) :
    dot g (vertex j) ≤ dot g y := by
  have e : dot g (vertex j) = g j := by simp [dot,vertex]
  rw [e]
  exact floor hy hj

/-- Relate a single observed objective decrease to any feasible competitor.
Here t can be any comparison step in (0,1]. -/
theorem decreaseBound (hp : 0 < η) (hy : Simplex y) {j : I}
    (hj : ∀ i, grad A b η x j ≤ grad A b η x i)
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
    t * (loss A b η x - loss A b η y) ≤
      loss A b η x - loss A b η (x + step A b η x (vertex j) • (vertex j - x)) +
      t^2 * (sse (fitted A (vertex j-x)) + η * sse (vertex j-x)) := by
  have a := lineSearch (A := A) (b := b) (x := x) (y := vertex j) hp t ht.le ht'
  have e (g : I → ℝ) : dot g (vertex j-x) = g j - dot g x := by
    simp [dot,vertex,mul_sub,sum_sub_distrib]
  conv_rhs at a => rw [line,e]
  linarith [mul_le_mul_of_nonneg_left (bound hp.le hy hj) ht.le]
end Weights

end
end CausalEconometrics.Synthetic
