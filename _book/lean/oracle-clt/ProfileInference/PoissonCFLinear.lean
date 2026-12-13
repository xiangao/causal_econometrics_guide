import ProfileInference.FormulaSpace
import ProfileInference.KernelFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Formula RichIV Dose
variable {I : Type} [Fintype I] {U V : Space I} (sub : U ≤ V)
include sub

theorem first (x : Vec I) :
    orth (U ⊔ ℝ ∙ orth V x) x = gain U V x := by
  let W : Space I := U ⊔ ℝ ∙ orth V x
  have m : x - gain U V x ∈ W := by
    refine Submodule.mem_sup.mpr ⟨U.starProjection x,U.starProjection_apply_mem _,orth V x,
      Submodule.mem_span_singleton_self _,?_⟩
    unfold orth gain
    abel
  have p : W.starProjection x = x - gain U V x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero m
    rintro z hz
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [sub_sub_cancel,inner_add_right,(U.mem_orthogonal' _).mp (available sub x).2 _ hu,
      real_inner_smul_right,(V.mem_orthogonal _).mp (orthMem V x) _ (available sub x).1]
    ring
  change x - W.starProjection x = _
  rw [p,sub_sub_cancel]

/-- Regression of y on the fitted treatment and U versus regression of
y on the original treatment, U and its first-stage residual. -/
theorem linear (x y : Vec I) (h : gain U V x ≠ 0) (b : ℝ) :
    Second U (V.starProjection x) (V.starProjection x) y b ↔
    Second (U ⊔ ℝ ∙ orth V x) x x y b := by
  have d : ⟪gain U V x,x⟫ ≠ 0 := by
    rw [relevant sub]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr h)
  have e : ⟪orth U (V.starProjection x),V.starProjection x⟫ = ⟪gain U V x,x⟫ := by
    rw [formula sub,pull _ (available sub x).1]
  rw [fwl _ _ _ _ (e.symm ▸ d),fwl _ _ _ _ (by rw [first sub]; exact d),
    e,formula sub,first sub]

theorem rank (x : Vec I) (h : gain U V x ≠ 0) (v : orth V x ≠ 0)
    {a b : ℝ} (fit : a • x + b • orth V x ∈ U) : a = 0 ∧ b = 0 := by
  have t := (U.mem_orthogonal' _).mp (available sub x).2 _ fit
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    (V.mem_orthogonal _).mp (orthMem V x) _ (available sub x).1,mul_zero,add_zero,
    relevant sub] at t
  have z := (mul_eq_zero.mp t).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  rw [z,zero_smul,zero_add] at fit
  have u := (V.mem_orthogonal' _).mp (orthMem V x) _ (sub fit)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at u
  exact ⟨z,(mul_eq_zero.mp u).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr v))⟩

end
end CausalEconometrics.PoissonCF
