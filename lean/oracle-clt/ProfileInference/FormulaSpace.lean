import ProfileInference.RichIVProjection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

open RichIV
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Submodule ℝ E} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]

/-- U represents predetermined information and V adds the shocks. -/
def gain (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (x : E) := V.starProjection x - U.starProjection x

def admissible (U V : Submodule ℝ E) (z : E) := z ∈ V ∧ z ∈ Uᗮ

variable (sub : U ≤ V) {x z u : E}

theorem pull (v : E) (hz : z ∈ U) : ⟪z,U.starProjection v⟫ = ⟪z,v⟫ := by
  rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hz]

omit [V.HasOrthogonalProjection] in
include sub in
theorem recenter (hz : z ∈ V) : admissible U V (orth U z) :=
  ⟨V.sub_mem hz (sub (U.starProjection_apply_mem z)),orthMem U z⟩

include sub in
theorem tower (x : E) : U.starProjection (V.starProjection x) = U.starProjection x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (U.starProjection_apply_mem x)
  intro z hz
  rw [real_inner_comm,inner_sub_right,pull _ (sub hz),pull _ hz,sub_self]

include sub in
theorem formula (x : E) : orth U (V.starProjection x) = gain U V x := by
  rw [orth,tower sub,gain]

include sub in
theorem available (x : E) : admissible U V (gain U V x) := by
  rw [← formula sub]
  exact recenter sub (V.starProjection_apply_mem _)

omit [U.HasOrthogonalProjection] in
theorem valid (hz : admissible U V z) (h : V.starProjection u ∈ U) : ⟪z,u⟫ = 0 := by
  rw [← pull u hz.1]
  exact (U.mem_orthogonal' _).mp hz.2 _ h

theorem moment (hz : admissible U V z) (x : E) : ⟪z,gain U V x⟫ = ⟪z,x⟫ := by
  rw [gain,inner_sub_right,pull _ hz.1,(U.mem_orthogonal' _).mp hz.2 _
    (U.starProjection_apply_mem x),sub_zero]

include sub in
theorem relevant (x : E) : ⟪gain U V x,x⟫ = ‖gain U V x‖^2 := by
  rw [← moment (available sub x) x,real_inner_self_eq_norm_sq]

include sub in
/-- Conditional mean exogeneity is also necessary for validity across
all centered formulas, including the incremental error prediction. -/
theorem every (u : E) :
    (∀ z, admissible U V z → ⟪z,u⟫ = 0) ↔ V.starProjection u = U.starProjection u := by
  constructor
  · intro h
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((moment (available sub u) u).trans (h _ (available sub u))))
  · intro h z hz
    exact valid hz (h.symm ▸ U.starProjection_apply_mem u)

theorem omitted (hz : z ∈ V) (h : V.starProjection u = U.starProjection u) :
    ⟪z,u⟫ = ⟪U.starProjection z,U.starProjection u⟫ := by
  rw [← pull u hz,h,Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]

omit [U.HasOrthogonalProjection] in
theorem identifies (hz : admissible U V z) (exog : V.starProjection u ∈ U)
    (first : ⟪z,x⟫ ≠ 0) (β b : ℝ) :
    ⟪z,β • x + u - b • x⟫ = 0 ↔ b = β := by
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    valid hz exog,add_zero,sub_eq_zero,mul_left_inj' first,eq_comm]

end
end CausalEconometrics.Formula
