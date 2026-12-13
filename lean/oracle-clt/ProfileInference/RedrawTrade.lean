import ProfileInference.RedrawGroup
import ProfileInference.RichIVProjection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open RichIV Synthetic.Assignment Formula
variable {E G J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : Submodule ℝ E) [U.HasOrthogonalProjection]

/-- The score is set to zero on a vanishing residual instrument. -/
def slope (z y : E) := ⟪orth U z,y⟫ / ‖orth U z‖^2

theorem residual (z y : E) : ⟪orth U z,orth U y⟫ = ⟪orth U z,y⟫ := by
  have h := (U.mem_orthogonal' _).mp (orthMem U z) _ (U.starProjection_apply_mem y)
  rw [show orth U y = y - U.starProjection y from rfl,inner_sub_right,h,sub_zero]

theorem regression (z y : E) [(U ⊔ ℝ ∙ z : Submodule ℝ E).HasOrthogonalProjection]
    (ne : orth U z ≠ 0) (b : ℝ) : Second U z z y b ↔ b = slope U z y := by
  have h : ⟪orth U z,z⟫ = ‖orth U z‖^2 := by
    rw [← residual U z z,real_inner_self_eq_norm_sq]
  rw [fwl U z z y (by rw [h]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)),h,slope]

theorem affine (z x y : E) (b : ℝ) :
    slope U z (y - b • x) = slope U z y - b * slope U z x := by
  simp only [slope,inner_sub_right,real_inner_smul_right,sub_div,mul_div_assoc]

theorem sums (z x y : E) (b : ℝ) :
    slope U z (y - b • x) =
    (⟪orth U z,orth U y⟫ - b * ⟪orth U z,orth U x⟫) / ⟪orth U z,orth U z⟫ := by
  rw [real_inner_self_eq_norm_sq,residual,residual,slope,inner_sub_right,real_inner_smul_right]

theorem cancel (z x y : E) (h : ⟪orth U z,x⟫ ≠ 0) :
    slope U z (y - (⟪orth U z,y⟫ / ⟪orth U z,x⟫) • x) = 0 := by
  rw [slope,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ h,sub_self,zero_div]

variable [Group G] [Fintype G] [Fintype J] [DecidableEq J]

/-- Conditional on the fixed controls and adjusted outcome, the observed
shock labels and all relative permutations are independent uniform group
elements. Treatment may change arbitrarily with the labels. -/
theorem trade (z x y : G → E) (β : ℝ) (v : E) (sharp : ∀ g, y g = β • x g + v)
    {α : ℝ} (ha : 0 ≤ α) :
    avg (fun u : Option J → G =>
      Lottery.mark (fun g => slope U (z g) (y (u none) - β • x (u none)))
        α (compose G J u) none) ≤ α := by
  simp_rw [sharp,add_sub_cancel_left]
  exact size _ ha

end
end CausalEconometrics.Redraw
