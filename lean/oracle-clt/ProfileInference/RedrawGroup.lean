import ProfileInference.LotteryMonteCarlo
import ProfileInference.FormulaCells

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Synthetic.Assignment Formula
variable {A J : Type} [Group A] [Fintype A] [Fintype J] [DecidableEq J]

/-- u none labels the observed assignment relative to a fixed list.
The remaining coordinates are independent reshuffles of that list's positions. -/
def compose (A J : Type) [Group A] : Equiv.Perm (Option J → A) where
  toFun u j := match j with
    | none => u none
    | some k => u none * u (some k)
  invFun v j := match j with
    | none => v none
    | some k => (v none)⁻¹ * v (some k)
  left_inv u := by funext j; cases j <;> simp
  right_inv u := by funext j; cases j <;> simp

omit [Group A] in
theorem uniform (s : A → ℝ) [Nonempty A] (i : J) {α : ℝ} (ha : 0 ≤ α) :
    avg (fun u => Lottery.mark s α u i) ≤ α := by
  have h := Lottery.valid s (fun _ => 1 / (Fintype.card (J → A) : ℝ))
    (fun _ => by positivity) (by simp [Fintype.card_ne_zero])
    (fun _ _ _ => rfl) i ha
  rw [← mul_sum,one_div,inv_mul_eq_div] at h
  exact h

theorem size (s : A → ℝ) {α : ℝ} (ha : 0 ≤ α) :
    avg (fun u => Lottery.mark s α (compose A J u) none) ≤ α := by
  unfold avg
  rw [Equiv.sum_comp (compose A J) (fun v => Lottery.mark s α v none)]
  exact uniform s none ha

omit [DecidableEq J] [Fintype A] in
theorem observed (s : A → ℝ) (u : Option J → A) :
    p (s ∘ compose A J u) none =
    (1 + ((univ.filter fun j => |s (u none)| ≤ |s (u none * u (some j))|).card : ℝ)) /
      (Fintype.card J + 1 : ℝ) := by
  unfold p tail
  rw [card_filter,Fintype.sum_option]
  simp only [card_filter,Function.comp_apply,compose,
    Equiv.coe_fn_mk,le_refl,ite_true,Fintype.card_option,Nat.cast_add,Nat.cast_one]
  rfl

end
end CausalEconometrics.Redraw
