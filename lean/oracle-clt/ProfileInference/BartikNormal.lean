import ProfileInference.BartikQuadratic

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]

/-- The score divided by its known standard deviation. -/
theorem normal {w : Vec K} (ne : w ≠ 0) :
    MeasurePreserving (fun z : Vec K => ⟪w,z⟫ / ‖w‖)
      (stdGaussian (Vec K)) (gaussianReal 0 1) := by
  let A : Space K := ⊤
  have h := independentCoordinates _ (frameOrthonormal A w (Submodule.mem_top) ne)
  have t := (measurePreserving_eval (fun _ : Option (Fin (df A)) => gaussianReal 0 1) none).comp h
  have eq : (fun z : Vec K => ⟪w,z⟫ / ‖w‖) =
      (fun y : Draw (df A) => y none) ∘ coordinates (frame A w) := by
    funext z
    change _ = ⟪‖w‖⁻¹ • w,z⟫
    rw [real_inner_smul_left,div_eq_inv_mul]
  rw [eq]
  exact t

theorem known (U : Space L) (s : K → Vec L) (u : Vec L) (ne : loading U s u ≠ 0)
    (x c : Vec K → Vec L) (ctrl : ∀ g, c g ∈ U) (β z : ℝ) :
    stdGaussian (Vec K) {g |
      let a := loading U s (c g + β • x g + u - β • x g)
      |⟪a,g⟫| ≤ z * ‖a‖} = gaussianReal 0 1 (central z) := by
  have hc : MeasurableSet (central z) := measurableSet_le (by fun_prop) measurable_const
  rw [← (normal ne).measure_preimage hc.nullMeasurableSet]
  have pos := norm_pos_iff.mpr ne
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,central,adjusted,structural _ _ _ _ (ctrl g),
    add_sub_cancel_left,abs_div,abs_of_pos pos,div_le_iff₀ pos]

def discr (A B C : ℝ) := B^2 - A*C

theorem squareForm (A B C t : ℝ) :
    A * (A*t^2 - 2*B*t + C) = (A*t-B)^2 - discr A B C := by
  unfold discr; ring

theorem interval {A B C : ℝ} (a : 0 < A) (d : 0 ≤ discr A B C) (t : ℝ) :
    A*t^2 - 2*B*t + C ≤ 0 ↔
    t ∈ Set.Icc ((B - Real.sqrt (discr A B C))/A) ((B + Real.sqrt (discr A B C))/A) := by
  rw [← mul_le_mul_iff_right₀ a,mul_zero,squareForm,sub_nonpos,← sq_abs,
    ← Real.le_sqrt (abs_nonneg _) d,abs_le,Set.mem_Icc,div_le_iff₀ a,le_div_iff₀ a]
  constructor <;> rintro ⟨h,l⟩ <;> constructor <;> linarith

theorem exterior {A B C : ℝ} (a : A < 0) (t : ℝ) :
    A*t^2 - 2*B*t + C ≤ 0 ↔ discr A B C ≤ (A*t-B)^2 := by
  rw [← mul_le_mul_iff_right₀ (neg_pos.mpr a),mul_zero,neg_mul,squareForm,neg_nonpos,sub_nonneg]

end
end CausalEconometrics.Bartik
