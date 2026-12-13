import ProfileInference.ControlIVSampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

def cross (i x y : Vec ι) (N : ℝ) := ⟪center i x,y⟫ / N

theorem crossSelf (i x : Vec ι) (N : ℝ) (hi : i ≠ 0) :
    cross i x x N = ‖center i x‖^2 / N := by
  have e : ⟪center i x,x⟫ = ⟪center i x,center i x⟫ := by
    conv_rhs => rhs; unfold center
    rw [inner_sub_right,real_inner_smul_right,real_inner_comm i (center i x),
      dotCenter _ _ hi,mul_zero,sub_zero]
  rw [cross,e,real_inner_self_eq_norm_sq]

theorem centeredCross (i x y : Vec ι) (N : ℝ) (hi : i ≠ 0) :
    cross i x y N = ⟪center i x,center i y⟫ / N := by
  unfold cross
  conv_rhs => lhs; rhs; unfold center
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm i (center i x),
    dotCenter _ _ hi,mul_zero,sub_zero]

variable (i z w y : Vec ι) (N : ℝ)

theorem crossStage (hi : i ≠ 0) (hz : center i z ≠ 0) :
    first i z w * cross i z z N = cross i z w N := by
  rw [crossSelf i z N hi,centeredCross i z w N hi,first,slope,← mul_div_assoc,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))]

theorem crossResidual :
    ⟪residual i z w,y⟫ / N = cross i w y N - first i z w * cross i z y N := by
  rw [residual,fittedW,inner_sub_left,real_inner_smul_left,sub_div,mul_div_assoc]
  rfl

theorem residualSize (hi : i ≠ 0) (hz : center i z ≠ 0) (hn : N ≠ 0) :
    ‖residual i z w‖^2 / N =
    cross i w w N - (cross i z w N)^2 / cross i z z N := by
  have a := crossStage i z w N hi hz
  have e : cross i z z N ≠ 0 := by
    rw [crossSelf i z N hi]
    exact div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) hn
  have ortho : ⟪residual i z w,w⟫ = ‖residual i z w‖^2 := by
    have u := firstNormal i z w hi hz
    conv_lhs => rhs; rw [treatmentSplit i z w]
    rw [inner_add_right,inner_add_right,real_inner_smul_right,fittedW,
      real_inner_smul_right,real_inner_comm i (residual i z w),u.1,
      real_inner_comm (center i z) (residual i z w)]
    change _ + first i z w * ⟪center i z,center (center i z) (center i w)⟫ + _ = _
    rw [dotCenter _ _ hz,real_inner_self_eq_norm_sq,mul_zero,mul_zero,zero_add,zero_add]
  rw [← ortho,crossResidual,← a]
  field_simp

theorem fittedRatios (hi : i ≠ 0) (hz : center i z ≠ 0) (hp : first i z w ≠ 0)
    (hr : residual i z w ≠ 0) (hn : N ≠ 0) :
    let D := build i z w hi hz hp hr
    D.beta y = cross i z y N / cross i z w N ∧
    D.rho y = (cross i w y N - D.beta y * cross i w w N) /
      (cross i w w N - cross i z w N ^ 2 / cross i z z N) := by
  intro D
  have e : cross i z w N ≠ 0 := by
    rw [← crossStage i z w N hi hz,crossSelf i z N hi]
    exact mul_ne_zero hp (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) hn)
  have b : D.beta y = cross i z y N / cross i z w N := by
    change ⟪first i z w • center i z,y⟫ / ‖first i z w • center i z‖^2 = _
    rw [← crossStage i z w N hi hz,crossSelf i z N hi,cross,
      real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have nz := norm_ne_zero_iff.mpr hz
    field_simp
  refine ⟨b,?_⟩
  have r := residualSize i z w N hi hz hn
  have k := crossStage i z w N hi hz
  have f : first i z w * cross i z w N = cross i z w N ^ 2 / cross i z z N := by
    have nz : cross i z z N ≠ 0 := by
      intro h
      exact e (by rw [← k,h,mul_zero])
    rw [eq_div_iff nz,← k]; ring
  rw [← f] at r
  have a : D.rho y * (‖residual i z w‖^2 / N) =
      cross i w y N - D.beta y * cross i w w N := by
    change (⟪residual i z w,y⟫ / ‖residual i z w‖^2 - D.beta y) * _ = _
    rw [sub_mul,← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero 2
      (norm_ne_zero_iff.mpr hr)),crossResidual,r]
    linear_combination first i z w * ((eq_div_iff e).mp b)
  rw [← f,← r,eq_div_iff (div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)) hn)]
  exact a

end
end CausalEconometrics.ControlIV
