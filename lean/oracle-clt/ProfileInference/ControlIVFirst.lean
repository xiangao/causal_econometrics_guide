import ProfileInference.KernelInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

def slope (x y : Vec ι) := ⟪x,y⟫ / ‖x‖^2
def center (i x : Vec ι) := x - slope i x • i

theorem dotCenter (i x : Vec ι) (hi : i ≠ 0) : ⟪i,center i x⟫ = 0 := by
  rw [center,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    slope,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)),sub_self]

theorem splitColumn (i x : Vec ι) : x = slope i x • i + center i x := by
  unfold center
  abel

/-- i is the intercept column. h is the centered fitted treatment and v
the first-stage residual. The three orthogonal columns must be nonzero. -/
structure Design (ι : Type) [Fintype ι] where
  i : Vec ι
  h : Vec ι
  v : Vec ι
  ni : i ≠ 0
  nh : h ≠ 0
  nv : v ≠ 0
  ih : ⟪i,h⟫ = 0
  iv : ⟪i,v⟫ = 0
  hv : ⟪h,v⟫ = 0

def first (i z w : Vec ι) := slope (center i z) (center i w)
def fittedW (i z w : Vec ι) := first i z w • center i z
def residual (i z w : Vec ι) := center i w - fittedW i z w

variable (i z w : Vec ι)

theorem firstNormal (hi : i ≠ 0) (hz : center i z ≠ 0) :
    ⟪i,residual i z w⟫ = 0 ∧ ⟪z,residual i z w⟫ = 0 := by
  have a : ⟪i,residual i z w⟫ = 0 := by
    rw [residual,fittedW,inner_sub_right,real_inner_smul_right,dotCenter i w hi,
      dotCenter i z hi,mul_zero,sub_self]
  refine ⟨a,?_⟩
  calc
    _ = ⟪slope i z • i + center i z,residual i z w⟫ :=
      congrArg (fun x => ⟪x,residual i z w⟫) (splitColumn i z)
    _ = 0 := by
      rw [inner_add_left,real_inner_smul_left,a,mul_zero,zero_add]
      exact dotCenter (center i z) (center i w) hz

theorem firstProjection (hi : i ≠ 0) (hz : center i z ≠ 0) :
    (augment (ℝ ∙ i) z).starProjection w = slope i w • i + fittedW i z w := by
  let F := augment (ℝ ∙ i) z
  have im : i ∈ F := within (ℝ ∙ i) z (Submodule.mem_span_singleton_self i)
  have zm : center i z ∈ F := F.sub_mem (extra _ _) (F.smul_mem _ im)
  have e : w - (slope i w • i + fittedW i z w) = residual i z w := by
    rw [← sub_sub]; rfl
  have n := firstNormal i z w hi hz
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact F.add_mem (F.smul_mem _ im) (F.smul_mem _ zm)
  have h : w - (slope i w • i + fittedW i z w) ∈ Fᗮ := by
    rw [e,show F = (ℝ ∙ i) ⊔ ℝ ∙ z from rfl,← Submodule.inf_orthogonal,
      Submodule.mem_inf]
    exact ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr n.1,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr n.2⟩
  exact (F.mem_orthogonal' _).mp h

def build (hi : i ≠ 0) (hz : center i z ≠ 0) (hp : first i z w ≠ 0)
    (hr : residual i z w ≠ 0) : Design ι where
  i := i
  h := fittedW i z w
  v := residual i z w
  ni := hi
  nh := smul_ne_zero hp hz
  nv := hr
  ih := by rw [fittedW,real_inner_smul_right,dotCenter i z hi,mul_zero]
  iv := (firstNormal i z w hi hz).1
  hv := by
    change ⟪first i z w • center i z, center (center i z) (center i w)⟫ = 0
    rw [real_inner_smul_left,dotCenter _ _ hz,mul_zero]

theorem treatmentSplit :
    w = slope i w • i + fittedW i z w + residual i z w := by
  unfold residual center
  abel

end
end CausalEconometrics.ControlIV
