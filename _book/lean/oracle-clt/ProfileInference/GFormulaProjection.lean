import ProfileInference.RichIVProjection

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

open scoped RealInnerProductSpace
open RichIV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : Submodule ℝ E) [U.HasOrthogonalProjection]
  (A B L Y : E) [(U ⊔ ℝ ∙ A : Submodule ℝ E).HasOrthogonalProjection]

def early := orth U A
def late := orth (U ⊔ ℝ ∙ A) B

theorem own (x : E) : ⟪orth U x,x⟫ = ‖orth U x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,show ⟪orth U x,orth U x⟫ =
      ⟪orth U x,x⟫ - ⟪orth U x,U.starProjection x⟫ by rw [← inner_sub_right]; rfl,
    (U.mem_orthogonal' _).mp (orthMem U x) _ (U.starProjection_apply_mem _),sub_zero]

def first := ⟪early U A,L⟫ / ‖early U A‖^2
def response := ⟪early U A,B⟫ / ‖early U A‖^2
def confounding := ⟪late U A B,L⟫ / ‖late U A B‖^2

/-- These are the two normal equations after removing U. -/
def normal (a b : ℝ) :=
  ⟪early U A,Y-a • A-b • B⟫ = 0 ∧ ⟪late U A B,Y-a • A-b • B⟫ = 0

theorem equations (g : E) (hg : g ∈ U) (a b : ℝ)
    (fit : Y-g-a • A-b • B ∈ (U ⊔ ℝ ∙ A ⊔ ℝ ∙ B : Submodule ℝ E)ᗮ) :
    normal U A B Y a b := by
  have e := (Submodule.mem_orthogonal _ _).mp fit
  have i := e (early U A) (Submodule.mem_sup_left (orthFull U A))
  have j := e (late U A B) (orthFull (U ⊔ ℝ ∙ A) B)
  have u := (U.mem_orthogonal' _).mp (orthMem U A) g hg
  have v := ((U ⊔ ℝ ∙ A : Submodule ℝ E).mem_orthogonal' _).mp
    (orthMem (U ⊔ ℝ ∙ A) B) g (Submodule.mem_sup_left hg)
  simp only [normal,early,late,inner_sub_right,u,v,sub_zero] at i j ⊢
  exact ⟨i,j⟩

/-- Apply this both in the observed sample and in population L².
The full outcome fit and the short fit use the same rows. -/
theorem omitted {a b d x y : ℝ}
    (ha : early U A ≠ 0) (hb : late U A B ≠ 0)
    (full : normal U A B (Y-d • L) a b) (short : normal U A B Y x y) :
    y = b + d * confounding U A B L ∧
    x = a + d * first U A L - d * confounding U A B L * response U A B ∧
    x+y - (a+b+d*first U A L) = d*confounding U A B L*(1-response U A B) := by
  have p := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have q := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have z : ⟪late U A B,A⟫ = 0 :=
    ((U ⊔ ℝ ∙ A : Submodule ℝ E).mem_orthogonal' _).mp (orthMem _ _) _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have i : ⟪early U A,A⟫ = ‖early U A‖^2 := own U A
  have j : ⟪late U A B,B⟫ = ‖late U A B‖^2 := own _ B
  simp only [normal,inner_sub_right,real_inner_smul_right,z,i,j,mul_zero,sub_zero] at full short
  have h : y = b+d*confounding U A B L := by
    rw [confounding]
    field_simp
    linarith [full.2,short.2]
  have k : x = a + d * first U A L - d * confounding U A B L * response U A B := by
    rw [← show y-b = d*confounding U A B L by linarith,first,response]
    field_simp
    linarith [full.1,short.1]
  exact ⟨h,k,by rw [k,h]; ring⟩

end
end CausalEconometrics.GFormula
