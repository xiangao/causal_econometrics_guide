import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : Submodule ℝ E) [U.HasOrthogonalProjection] (z w y : E)

def orth := z - U.starProjection z

theorem orthMem : orth U z ∈ Uᗮ := U.sub_starProjection_mem_orthogonal z

theorem orthFull : orth U z ∈ U ⊔ ℝ ∙ z :=
  (U ⊔ ℝ ∙ z : Submodule ℝ E).sub_mem
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
    (Submodule.mem_sup_left (U.starProjection_apply_mem _))

theorem spanFit {h : E} (hh : h ∈ U ⊔ ℝ ∙ z)
    (rel : ⟪orth U z,h⟫ ≠ 0) : U ⊔ ℝ ∙ h = U ⊔ ℝ ∙ z := by
  have hin : h ∉ U := fun he => rel ((U.mem_orthogonal' _).mp (orthMem U z) _ he)
  obtain ⟨g,hg,a,ha,e⟩ := Submodule.mem_sup.mp hh
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp ha
  have nz : b ≠ 0 := by
    intro be
    rw [be,zero_smul,add_zero] at e
    exact hin (e ▸ hg)
  refine le_antisymm (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hh))
    (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_))
  have v : b • z ∈ U ⊔ ℝ ∙ h := by
    rw [show b • z = h - g by rw [← e]; abel]
    exact (U ⊔ ℝ ∙ h : Submodule ℝ E).sub_mem
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h))
      (Submodule.mem_sup_left hg)
  simpa [smul_smul,nz] using (U ⊔ ℝ ∙ h : Submodule ℝ E).smul_mem b⁻¹ v

variable [(U ⊔ ℝ ∙ z : Submodule ℝ E).HasOrthogonalProjection]

def fitted := (U ⊔ ℝ ∙ z : Submodule ℝ E).starProjection w

theorem fittedInner : ⟪orth U z,fitted U z w⟫ = ⟪orth U z,w⟫ := by
  rw [fitted,← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (orthFull U z)]

theorem secondSpan (rel : ⟪orth U z,w⟫ ≠ 0) :
    U ⊔ ℝ ∙ fitted U z w = U ⊔ ℝ ∙ z :=
  spanFit U z ((U ⊔ ℝ ∙ z : Submodule ℝ E).starProjection_apply_mem w)
    (by rwa [fittedInner])

/-- The second-stage residual is orthogonal to every included control
and to fitted treatment. The nuisance coefficient vector need not be unique. -/
def Second (b : ℝ) :=
  ∃ g ∈ U, y - (g + b • fitted U z w) ∈ (U ⊔ ℝ ∙ fitted U z w : Submodule ℝ E)ᗮ

theorem fwl (rel : ⟪orth U z,w⟫ ≠ 0) (b : ℝ) :
    Second U z w y b ↔ b = ⟪orth U z,y⟫ / ⟪orth U z,w⟫ := by
  let H := fitted U z w
  have s := secondSpan U z w rel
  unfold Second
  rw [s,eq_div_iff rel]
  constructor
  · rintro ⟨g,hg,e⟩
    have t := (Submodule.mem_orthogonal _ _).mp e _ (orthFull U z)
    rw [inner_sub_right,inner_add_right,(U.mem_orthogonal' _).mp (orthMem U z) g hg,
      zero_add,real_inner_smul_right,fittedInner] at t
    exact (sub_eq_zero.mp t).symm
  · intro hb
    let r := y - b • H
    let g := U.starProjection r
    have t : r - g ∈ Uᗮ := U.sub_starProjection_mem_orthogonal r
    have e : ⟪orth U z,r - g⟫ = 0 := by
      rw [inner_sub_right,(U.mem_orthogonal' _).mp (orthMem U z) g
        (U.starProjection_apply_mem r),sub_zero]
      unfold r H
      rw [inner_sub_right,real_inner_smul_right,fittedInner,hb,sub_self]
    unfold orth at e
    rw [inner_sub_left,(U.mem_orthogonal _).mp t _ (U.starProjection_apply_mem z),
      sub_zero] at e
    refine ⟨g,U.starProjection_apply_mem r,?_⟩
    rw [show y - (g + b • fitted U z w) = r - g by unfold r H; abel,
      ← Submodule.inf_orthogonal,Submodule.mem_inf]
    exact ⟨t,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr e⟩

end
end CausalEconometrics.RichIV
