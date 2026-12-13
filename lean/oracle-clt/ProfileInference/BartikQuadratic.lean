import ProfileInference.BartikStudent

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]
variable (V : Space K) {w : Vec K}

theorem numerator (hw : w ∈ Vᗮ) (g : Vec K) :
    ⟪w,Vᗮ.starProjection g⟫ = ⟪w,g⟫ := by
  rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hw]

def radius (V : Space K) (g : Vec K) (q : ℝ) :=
  q^2 * ‖Vᗮ.starProjection g‖^2 / ((Fintype.card K - finrank ℝ V - 1 : ℕ) + q^2 : ℝ)

theorem squared (hw : w ∈ Vᗮ) (n : finrank ℝ V + 1 < Fintype.card K)
    (g : Vec K) {q : ℝ} (hq : 0 ≤ q) :
    pass V w g q ↔ ⟪w,g⟫^2 ≤ radius V g q * ‖w‖^2 := by
  by_cases ne : w = 0
  · simp [ne,pass]
  have out := outside V hw ne
  have e := residualSplit V w g out
  rw [numerator V hw,Submodule.starProjection_eq_self_iff.mpr hw] at e
  have eq : ‖Vᗮ.starProjection g‖^2 * ‖w‖^2 =
      ‖(augment V w)ᗮ.starProjection g‖^2 * ‖w‖^2 + ⟪w,g⟫^2 := by
    rw [e,add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))]
  have d : 0 < ((Fintype.card K - finrank ℝ V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card K - finrank ℝ V - 1)
  rw [pass,scale,kernelDF V w out,← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,
    mul_pow,mul_pow,div_pow,Real.sq_sqrt d.le,radius,div_mul_eq_mul_div,mul_assoc (q^2),eq,
    ← mul_div_assoc,← mul_div_assoc,le_div_iff₀ d,le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

def poly (a b : Vec K) (g : Vec K) (r t : ℝ) :=
  (⟪b,g⟫^2 - r*‖b‖^2)*t^2 - 2*(⟪a,g⟫*⟪b,g⟫ - r*⟪a,b⟫)*t +
    (⟪a,g⟫^2 - r*‖a‖^2)

theorem inversion (U : Space L) (s : K → Vec L) (link : Linked U s V)
    (n : finrank ℝ V + 1 < Fintype.card K) (x y : Vec L) (g : Vec K) {q : ℝ}
    (hq : 0 ≤ q) (t : ℝ) :
    accepts U s V y x g q t ↔ poly (loading U s y) (loading U s x) g (radius V g q) t ≤ 0 := by
  rw [accepts,squared V ((linkedIff U s V).mp link _) n _ hq,adjusted,
    inner_sub_left,real_inner_smul_left,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← sub_nonpos,poly]
  ring_nf

/-- The quadratic leading coefficient is positive exactly when the
corresponding test with treatment as response rejects zero. -/
theorem boundedCriterion (hw : w ∈ Vᗮ) (n : finrank ℝ V + 1 < Fintype.card K)
    (g : Vec K) {q : ℝ} (hq : 0 ≤ q) :
    0 < ⟪w,g⟫^2 - radius V g q * ‖w‖^2 ↔ ¬ pass V w g q := by
  rw [squared V hw n g hq,not_le,sub_pos]

end
end CausalEconometrics.Bartik
