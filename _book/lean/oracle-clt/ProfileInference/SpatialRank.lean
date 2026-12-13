import ProfileInference.SpatialNull

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

namespace Regression
variable {I J : Type} [Fintype I] [Fintype J]
  {X : I → J → ℝ} {D : Cell I} {a b v : J → ℝ}

/-- q is the fitted joint probability of being in the treated
cohort at exposure g. The control score is held fixed. -/
def estimate (X : I → J → ℝ) (D : Cell I) (p q control : I → ℝ) (b : J → ℝ) :=
  avg p (D.adjusted true q (fitted X b) - control)

theorem scoreShift (z : Null X D v) (p q control : I → ℝ) (b : J → ℝ) (s : ℝ) :
    estimate X D p q control (step b v s) =
      estimate X D p q control b + s * avg p (fitted X v) := by
  unfold estimate avg moment
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Cell.adjusted,along]
  by_cases h : D.flag true i = 0
  · rw [h,zero_div]
    ring
  rw [z i h]
  ring

/-- Uniqueness of the estimate requires only that the target
average annihilate all directions invisible in the training rows. -/
theorem uniqueEstimate (h : Optimal X D b) (p q control : I → ℝ) :
    (∀ a, Optimal X D a → estimate X D p q control a = estimate X D p q control b) ↔
      ∀ v, Null X D v → avg p (fitted X v) = 0 := by
  constructor
  · intro k v z
    have e := k _ (optimalAlong h z 1)
    rw [scoreShift z,one_mul] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  intro k a ha
  have z := uniqueOnTraining ha h
  have e := scoreShift z p q control b 1
  rw [k _ z,mul_zero,add_zero,show step b (a-b) 1 = a by ext; simp [step]] at e
  exact e

theorem arbitraryEstimate (h : Optimal X D b) (z : Null X D v)
    {p : I → ℝ} (nz : avg p (fitted X v) ≠ 0) (q control : I → ℝ) (target : ℝ) :
    ∃ a, Optimal X D a ∧ (∀ i, D.flag true i ≠ 0 → fitted X a i = fitted X b i) ∧
      estimate X D p q control a = target := by
  let s := (target - estimate X D p q control b) / avg p (fitted X v)
  refine ⟨_,optimalAlong h z s,fun i hi => by simp [along,z i hi],?_⟩
  rw [scoreShift z]
  unfold s
  rw [div_mul_cancel₀ _ nz,add_sub_cancel]

theorem certificate {v : J → ℝ}
    (e : ∑ i, fitted X v i = (Fintype.card I : ℝ)) [Nonempty I] :
    avg (fun _ => 1) (fitted X v) = 1 := by
  simp [avg,moment,total,e]

end Regression

end
end CausalEconometrics.Spatial
