import ProfileInference.RedrawSchool
import ProfileInference.RedrawOrbit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula
variable {G J : Type} [Group G] [Fintype G] [Fintype J] [DecidableEq J]

def samples {H : Subgroup G} (g : G) (v : J → H) : Option J → G
  | none => g
  | some j => g * (v j).val

theorem subgroup (H : Subgroup G) [Fintype H] (s : G → G → ℝ)
    (stable : ∀ g, ∀ h : H, s (g * h.val) = s g) {α : ℝ} (ha : 0 ≤ α) :
    avg (fun g => avg (fun v : J → H => Lottery.mark (s g) α (samples g v) none)) ≤ α := by
  apply restrict H
  intro g
  have e (u : Option J → H) :
      s (g * (u none).val) ∘ samples (g * (u none).val) (fun j => u (some j)) =
      (fun h : H => s g (g * h.val)) ∘ compose H J u := by
    rw [stable]
    funext i
    cases i with
    | none => rfl
    | some j =>
      change s g (g * (u none).val * (u (some j)).val) =
        s g (g * ((u none).val * (u (some j)).val))
      rw [mul_assoc]
  unfold Lottery.mark
  simp_rw [e]
  exact size _ ha

variable {K : Type} [Fintype K] [DecidableEq K]

/-- A full uniform permutation generates the observed assignment.
Only nonfocal labels are redrawn. -/
theorem spillover (F : Finset K) [Fintype (blocks (strata F))]
    (d : K → ℝ) (u : K → ℝ → ℝ) (H : K → K → ℝ) (β : ℝ)
    (y : Equiv.Perm K → K → ℝ)
    (h : ∀ π, ∀ i : F, y π i = u i (d (π i)) + β*score (H i) d π)
    (stat : (F → ℝ) → Equiv.Perm K → ℝ) {α : ℝ} (ha : 0 ≤ α) :
    avg (fun π => avg (fun v : J → blocks (strata F) =>
      Lottery.mark (stat (fun i : F => y π i - β*score (H i) d π))
        α (samples π v) none)) ≤ α := by
  simp_rw [h,add_sub_cancel_right]
  refine subgroup (blocks (strata F)) (fun π => stat (fun i : F => u i (d (π i)))) ?_ ha
  intro π e
  congr 1
  funext i
  rw [Equiv.Perm.mul_apply,fixedLabel]

end
end CausalEconometrics.Redraw
