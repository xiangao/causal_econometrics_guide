import ProfileInference.FormulaSpace

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

open RichIV
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
  {C : Submodule ℝ E} [C.HasOrthogonalProjection] {z m : E}

theorem controls (sub : C ≤ U) (hm : U.starProjection z ∈ C) :
    C.starProjection z = U.starProjection z := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hm
  intro a ha
  exact (U.mem_orthogonal' _).mp (orthMem U z) a (sub ha)

theorem adjusted (hm : m ∈ C) (z : E) : orth C (z-m) = orth C z := by
  rw [orth,orth,map_sub,Submodule.starProjection_eq_self_iff.mpr hm]
  abel

theorem fitControl [(C ⊔ ℝ ∙ z : Submodule ℝ E).HasOrthogonalProjection]
    (sub : C ≤ U) (hm : U.starProjection z ∈ C) (x y : E)
    (rel : ⟪orth U z,x⟫ ≠ 0) (b : ℝ) :
    Second C z x y b ↔ b = ⟪orth U z,y⟫ / ⟪orth U z,x⟫ := by
  have h : orth C z = orth U z := by rw [orth,orth,controls sub hm]
  rw [← h] at rel ⊢
  exact fwl C z x y rel b

omit [C.HasOrthogonalProjection] in
theorem own [(C ⊔ ℝ ∙ (z-m) : Submodule ℝ E).HasOrthogonalProjection]
    (hm : m ∈ C) : fitted C (z-m) z = z := by
  apply Submodule.starProjection_eq_self_iff.mpr
  exact Submodule.mem_sup.mpr ⟨m,hm,z-m,Submodule.mem_span_singleton_self _,by abel⟩

/-- Partial out the intercept first. m is the centered control,
d is the centered formula net of its design expectation. -/
theorem imbalance (d m : E) (ne : m ≠ 0) :
    ⟪m,d+m⟫ / ‖m‖^2 = 1 + ⟪m,d⟫ / ‖m‖^2 := by
  rw [inner_add_right,real_inner_self_eq_norm_sq,add_div,div_self
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne)),add_comm]

theorem sampleGap (d h x y m : E) (a : ℝ)
    (split : d = h + (a-1) • m) (rel : ⟪d,x⟫ ≠ 0) (stage : ⟪h,x⟫ ≠ 0) :
    ⟪d,y⟫ / ⟪d,x⟫ - ⟪h,y⟫ / ⟪h,x⟫ =
      (a-1) * ⟪m,y - (⟪h,y⟫ / ⟪h,x⟫) • x⟫ / ⟪d,x⟫ := by
  rw [sub_eq_iff_eq_add,div_eq_iff rel,add_mul,div_mul_cancel₀ _ rel,
    split,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_sub_right,real_inner_smul_right]
  field_simp
  ring

end
end CausalEconometrics.Formula
