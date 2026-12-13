import ProfileInference.RichIVProjection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open RichIV
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U M S : Submodule ℝ E} [U.HasOrthogonalProjection] [M.HasOrthogonalProjection]
  [(U ⊔ S : Submodule ℝ E).HasOrthogonalProjection]

/-- U contains unit indicators and S is the space of first-stage regressors.
M includes the regressors and their unit projections. -/
theorem within (sm : S ≤ M) (ms : M ≤ U ⊔ S)
    (means : ∀ s ∈ S, U.starProjection s ∈ M) (x : E) :
    orth (U ⊔ S) x = orth U (orth M x) := by
  let v := orth M x
  have h : orth U v ∈ (U ⊔ S : Submodule ℝ E)ᗮ := by
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro y hy
    obtain ⟨a,ha,s,hs,rfl⟩ := Submodule.mem_sup.mp hy
    rw [inner_add_right,(U.mem_orthogonal' _).mp (orthMem U v) a ha,zero_add,
      orth,inner_sub_left,Submodule.inner_starProjection_left_eq_right]
    have e := (M.mem_orthogonal' _).mp (orthMem M x)
    exact sub_eq_zero.mpr ((e s (sm hs)).trans (e _ (means s hs)).symm)
  have f : x - orth U v ∈ U ⊔ S := by
    rw [show x - orth U v = M.starProjection x + U.starProjection v by
      unfold v orth; abel]
    exact (U ⊔ S : Submodule ℝ E).add_mem (ms (M.starProjection_apply_mem x))
      (Submodule.mem_sup_left (U.starProjection_apply_mem _))
  have t : (U ⊔ S : Submodule ℝ E).starProjection x = x - orth U v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero f
    intro a ha
    rw [sub_sub_cancel]
    exact (Submodule.mem_orthogonal' _ _).mp h _ ha
  rw [orth,t,sub_sub_cancel]

theorem residualShift (sm : S ≤ M) (ms : M ≤ U ⊔ S)
    (means : ∀ s ∈ S, U.starProjection s ∈ M) (x : E) :
    orth M x - orth (U ⊔ S) x ∈ U := by
  rw [within sm ms means,show orth U (orth M x) =
    orth M x - U.starProjection (orth M x) from rfl,sub_sub_cancel]
  exact U.starProjection_apply_mem _

/-- The literal construction from the regressors and their means. -/
def mundlak (U S : Submodule ℝ E) [U.HasOrthogonalProjection] :=
  S ⊔ S.map U.starProjection.toLinearMap

theorem actual (U S : Submodule ℝ E) [U.HasOrthogonalProjection]
    [(mundlak U S).HasOrthogonalProjection] [(U ⊔ S : Submodule ℝ E).HasOrthogonalProjection]
    (x : E) : orth (mundlak U S) x - orth (U ⊔ S) x ∈ U := by
  apply residualShift (S := S) (M := mundlak U S) le_sup_left
  · refine sup_le le_sup_right ?_
    rintro y ⟨v,_,rfl⟩
    exact Submodule.mem_sup_left (U.starProjection_apply_mem _)
  · exact fun s hs => Submodule.mem_sup_right ⟨s,hs,rfl⟩

end
end CausalEconometrics.PoissonCF
