import ProfileInference.ControlIVFirst

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

theorem extend (A : Space ι) {v : Vec ι} (hv : v ∈ Aᗮ) (hn : v ≠ 0) (y : Vec ι) :
    (augment A v).starProjection y = A.starProjection y + slope v y • v := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact (augment A v).add_mem (within A v (A.starProjection_apply_mem y))
      ((augment A v).smul_mem _ (extra _ _))
  have he : y - (A.starProjection y + slope v y • v) ∈ (augment A v)ᗮ := by
    rw [augment,← Submodule.inf_orthogonal,Submodule.mem_inf,← sub_sub]
    refine ⟨Aᗮ.sub_mem (A.sub_starProjection_mem_orthogonal y) (Aᗮ.smul_mem _ hv),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
    rw [inner_sub_right,inner_sub_right,(A.mem_orthogonal' _).mp hv _
      (A.starProjection_apply_mem y),sub_zero,← inner_sub_right]
    exact dotCenter v y hn
  exact ((augment A v).mem_orthogonal' _).mp he

theorem extraRank (A : Space ι) {v : Vec ι} (hv : v ∈ Aᗮ) (hn : v ≠ 0) :
    finrank ℝ (augment A v) = finrank ℝ A + 1 := by
  have ha : v ∉ A := by
    intro h
    exact hn (inner_self_eq_zero.mp ((A.mem_orthogonal _).mp hv v h))
  have hd : Disjoint A (ℝ ∙ v) := Submodule.disjoint_span_singleton.mpr (fun e => (ha e).elim)
  have dim := A.finrank_sup_add_finrank_inf_eq (ℝ ∙ v)
  rwa [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hn] at dim

namespace Design
variable (D : Design ι)
def stage := augment (ℝ ∙ D.i) D.h
def full := augment D.stage D.v
def treatment (m : ℝ) := m • D.i + D.h + D.v
def fitted (m : ℝ) := m • D.i + D.h
def beta (y : Vec ι) := slope D.h y
def rho (y : Vec ι) := slope D.v y - D.beta y

theorem hPerp : D.h ∈ (ℝ ∙ D.i)ᗮ :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mpr D.ih

theorem vPerp : D.v ∈ D.stageᗮ := by
  rw [stage,augment,← Submodule.inf_orthogonal,Submodule.mem_inf]
  exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr D.iv,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr D.hv⟩

theorem degrees : df D.full = Fintype.card ι - 3 := by
  rw [dfCount,full,extraRank _ D.vPerp D.nv,stage,extraRank _ D.hPerp D.nh,
    finrank_span_singleton D.ni]

theorem imem : D.i ∈ D.full :=
  within D.stage D.v (within _ _ (Submodule.mem_span_singleton_self _))

theorem hmem : D.h ∈ D.full := within D.stage D.v (extra _ _)
theorem vmem : D.v ∈ D.full := extra _ _

theorem stageFit (y : Vec ι) :
    D.stage.starProjection y = slope D.i y • D.i + D.beta y • D.h := by
  have e : (ℝ ∙ D.i).starProjection y = slope D.i y • D.i := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    exact ((ℝ ∙ D.i).mem_orthogonal' _).mp
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (dotCenter D.i y D.ni))
  rw [stage,extend _ D.hPerp D.nh,e]
  rfl

theorem manual (m : ℝ) (y : Vec ι) :
    D.stage.starProjection y =
      (slope D.i y - D.beta y * m) • D.i + D.beta y • D.fitted m := by
  rw [D.stageFit,fitted,smul_add,sub_smul,mul_smul]
  abel

theorem augmented (m : ℝ) (y : Vec ι) :
    D.full.starProjection y = (slope D.i y - D.beta y * m) • D.i +
      D.beta y • D.treatment m + D.rho y • D.v := by
  rw [full,extend _ D.vPerp D.nv,D.manual m,fitted,treatment,rho,sub_smul (slope D.v y),
    smul_add (D.beta y) (m • D.i + D.h)]
  abel

theorem spanEq (m : ℝ) :
    augment (augment (ℝ ∙ D.i) (D.treatment m)) D.v = D.full := by
  let A := augment (ℝ ∙ D.i) (D.treatment m)
  have im : D.i ∈ A := within _ _ (Submodule.mem_span_singleton_self _)
  have tm : D.treatment m ∈ A := extra _ _
  have vm : D.v ∈ augment A D.v := extra _ _
  have hm : D.h ∈ augment A D.v := by
    have e : D.h = D.treatment m - m • D.i - D.v := by unfold treatment; abel
    rw [e]
    exact (augment A D.v).sub_mem (within A D.v (A.sub_mem tm (A.smul_mem _ im))) vm
  have tf : D.treatment m ∈ D.full :=
    D.full.add_mem (D.full.add_mem (D.full.smul_mem _ D.imem) D.hmem) D.vmem
  apply le_antisymm
  · exact sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr D.imem)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr tf))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr D.vmem)
  · exact sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (within A D.v im))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hm))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr vm)

end Design

end
end CausalEconometrics.ControlIV
