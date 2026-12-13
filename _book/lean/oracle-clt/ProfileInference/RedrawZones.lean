import ProfileInference.RedrawExample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula

def decline (s b : ℝ) := -3/5*b - 10*s

theorem zones :
    let P : Fin 3 → ℝ := fun _ => 3
    let Q : Fin 3 → ℝ := ![0,0,3]
    let x := mix P Q
    let y := mix (decline (3/10) ∘ P) (decline (1/10) ∘ Q)
    let z := mix (net P) (net Q)
    avg P = 3 ∧ avg Q = 1 ∧ weight P P = 0 ∧ weight Q Q = 2 ∧
    weight x x ≠ 0 ∧ weight x y / weight x x = -11/10 ∧
    weight z x ≠ 0 ∧ weight z y / weight z x = -3/5 ∧
    (y (true,0)-y (false,0))/(x (true,0)-x (false,0)) = -19/15 := by
  norm_num [weight,avg,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,
    mix,net,decline]

/-- Two period intercepts and a shared slope on the manufacturing
share cannot span the expected instrument if each period has variation. -/
theorem twoSlopes (s t : Bool → ℝ) (hs : s false ≠ s true) (ht : t false ≠ t true)
    (a b c : ℝ) :
    ¬ ((∀ i, s i * 4.8 = a + c*s i) ∧ (∀ i, t i * 17.3 = b + c*t i)) := by
  rintro ⟨h,k⟩
  have l : 4.8 = c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hs)
    linarith [h false,h true]
  have r : 17.3 = c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
    linarith [k false,k true]
  linarith

end
end CausalEconometrics.Redraw
