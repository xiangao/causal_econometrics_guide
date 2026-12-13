import ProfileInference.SynthKKT

namespace CausalEconometrics.Synthetic
noncomputable section
open Finset

namespace Weights
variable {I T : Type} [Fintype I] [Fintype T]
  {A : T → I → ℝ} {b : T → ℝ} {η : ℝ} {x y : I → ℝ}

def clip (r : ℝ) := min 1 (max 0 r)

theorem clipped (r : ℝ) : 0 ≤ clip r ∧ clip r ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem nearest (r t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (clip r - r)^2 ≤ (t-r)^2 := by
  unfold clip
  rcases le_total r 0 with h|h
  · rw [max_eq_left h,min_eq_right zero_le_one]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) _
  rw [max_eq_right h]
  rcases le_total r 1 with k|k
  · rw [min_eq_right k,sub_self]; simpa using sq_nonneg (t-r)
  rw [min_eq_left k,← neg_sq,← neg_sq (t-r)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem quadraticMin (g c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    2 * clip (-g/c) * g + clip (-g/c)^2 * c ≤ 2*t*g + t^2*c := by
  have e (u : ℝ) : 2*u*g + u^2*c = c*(u-(-g/c))^2 - g^2/c := by
    field_simp
    ring
  rw [e,e]
  exact sub_le_sub (mul_le_mul_of_nonneg_left (nearest _ _ ht ht') hc.le) le_rfl

def step (A : T → I → ℝ) (b : T → ℝ) (η : ℝ) (x y : I → ℝ) :=
  clip (-dot (grad A b η x) (y-x) / (sse (fitted A (y-x)) + η * sse (y-x)))

theorem feasible (hx : Simplex x) (hy : Simplex y) :
    Simplex (x + step A b η x y • (y-x)) :=
  segment hx hy _ (clipped _).1 (clipped _).2

/-- The line search is exact, including an unchanged vertex. The iteration
limit alone supplies no certificate for the full simplex. -/
theorem lineSearch (hp : 0 < η) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    loss A b η (x + step A b η x y • (y-x)) ≤ loss A b η (x + t • (y-x)) := by
  by_cases eq : y = x
  · simp [eq]
  have pos := add_pos_of_nonneg_of_pos (nonneg (fitted A (y-x))) (mul_pos hp (positive eq))
  rw [line,line,add_assoc,add_assoc (loss A b η x) (2*t*_)]
  exact add_le_add_right (quadraticMin _ _ t pos ht ht') _
end Weights

end
end CausalEconometrics.Synthetic
