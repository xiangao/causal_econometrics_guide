import ProfileInference.StaggeredFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Projection
variable {A N : Type} [AddCommGroup A] [Module ℝ A] [Fintype N]

def pair (v y : N → ℝ) := ∑ i, v i * y i

theorem flip (v y : N → ℝ) : pair v y = pair y v := by simp [pair,mul_comm]

theorem subtract (v y z : N → ℝ) : pair v (y - z) = pair v y - pair v z := by
  simp [pair, mul_sub, sum_sub_distrib]

variable (X : A →ₗ[ℝ] (N → ℝ))

def proj (y : N → ℝ) := X (ols X y)

theorem pythagoras (y : N → ℝ) (q : A) :
    loss X y q = loss X (proj X y) q + loss X y (ols X y) :=
  (leastSquares X).choose_spec y q

theorem crossTerm (y : N → ℝ) (q : A) :
    loss X y q + 2 * pair (X q) y = loss X y 0 + loss X (X q) 0 := by
  simp only [loss, pair, mul_sum, ← sum_add_distrib, map_zero, Pi.zero_apply]
  apply sum_congr rfl
  intro i _
  ring

theorem normal (y : N → ℝ) (q : A) :
    pair (X q) (proj X y) = pair (X q) y := by
  linarith only [crossTerm X y q, crossTerm X (proj X y) q,
    pythagoras X y q, pythagoras X y 0]

theorem transpose (w y : N → ℝ) :
    pair w (proj X y) = pair (proj X w) y := by
  rw [flip w, show pair (proj X y) w = pair (proj X y) (proj X w) from (normal X w (ols X y)).symm, flip _ (proj X w)]
  exact normal X y (ols X w)

theorem separates (v w : N → ℝ) (h : ∀ y, pair v y = pair w y) : v = w := by
  classical
  funext i
  simpa [pair, Pi.single_apply] using h (Pi.single i 1)

theorem exactIff (w : N → ℝ) :
    (∀ y, pair w (proj X y) = pair w y) ↔ ∃ q, X q = w := by
  constructor
  · intro h
    exact ⟨ols X w, separates (proj X w) w (fun y => (transpose X w y).symm.trans (h y))⟩
  · rintro ⟨q,rfl⟩ y
    exact normal X y q

/-- The omitted component of the desired contrast itself is a witness. -/
theorem witness (w : N → ℝ) (h : ¬ ∃ q, X q = w) :
    pair w (proj X w) < pair w w := by
  have pos : 0 < loss X w (ols X w) := by
    apply lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _)
    intro e
    apply h
    refine ⟨ols X w, ?_⟩
    funext i
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp e.symm i (mem_univ i)))).symm
  have norm (y : N → ℝ) : loss X y 0 = pair y y := by simp [loss,pair,sq]
  have eq := pythagoras X w 0
  rw [norm, norm] at eq
  rw [flip w, show pair (proj X w) w = pair (proj X w) (proj X w) from (normal X w (ols X w)).symm]
  linarith

end Projection

end
end CausalEconometrics.Staggered
