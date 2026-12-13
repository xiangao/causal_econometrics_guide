module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Moments.Covariance
public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z W V U : Ω → ℝ}

theorem firstMoment {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (mz : StronglyMeasurable[m] Z) (hz : MemLp Z 2 P) (hw : MemLp W 2 P)
    (hv : MemLp V 2 P) (ev : V =ᵐ[P] W - P[W | m]) :
    (∫ ω, V ω ∂P) = 0 ∧ (∫ ω, Z ω * V ω ∂P) = 0 ∧ cov[Z,V; P] = 0 := by
  have ew : Integrable W P := hw.integrable (by norm_num)
  have a : (∫ ω, V ω ∂P) = 0 := by
    rw [integral_congr_ae ev,integral_sub' ew integrable_condExp,integral_condExp hm,sub_self]
  have b : (∫ ω, (Z * V) ω ∂P) = 0 := by
    have pull := condExp_mul_of_stronglyMeasurable_left mz (hz.integrable_mul hw) ew
    have e : Z * V =ᵐ[P] Z * W - P[Z * W | m] := by
      filter_upwards [ev,pull] with ω e f
      simp [e,f,mul_sub]
    rw [integral_congr_ae e,integral_sub' (hz.integrable_mul hw) integrable_condExp,
      integral_condExp hm,sub_self]
  exact ⟨a,b,by rw [covariance_eq_sub hz hv,a,b,mul_zero,sub_zero]⟩

omit [IsProbabilityMeasure P] in
/-- Both instrument moments in Equation 3 hold for every r. -/
theorem allCoefficients (hz : MemLp Z 2 P) (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (zu : (∫ ω, Z ω * U ω ∂P) = 0) (zv : (∫ ω, Z ω * V ω ∂P) = 0) (r : ℝ) :
    (∫ ω, Z ω * (U ω - r * V ω) ∂P) = 0 := by
  have eq (ω : Ω) : Z ω * (U ω - r * V ω) = (Z * U) ω - r * (Z * V) ω := by
    simp only [Pi.mul_apply]; ring
  simp_rw [eq]
  change (∫ ω, (Z * U) ω ∂P) = 0 at zu
  change (∫ ω, (Z * V) ω ∂P) = 0 at zv
  rw [integral_sub (hz.integrable_mul hu) ((hz.integrable_mul hv).const_mul r),
    integral_const_mul,zu,zv,mul_zero,sub_zero]

theorem selectCoefficient (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (vv : 0 < cov[V,V; P]) (r : ℝ) :
    cov[V,U - r • V; P] = 0 ↔ r = cov[V,U; P] / cov[V,V; P] := by
  rw [covariance_sub_right hv hu (hv.const_smul r),covariance_smul_right,
    sub_eq_zero,eq_div_iff vv.ne',eq_comm]

/-- Only the affine part of the first stage is needed for the IV slope.
An intercept can be absorbed into U because covariances center both variables. -/
theorem population (hz : MemLp Z 2 P) (hw : MemLp W 2 P) (hu : MemLp U 2 P)
    (zu : cov[Z,U; P] = 0) (zz : 0 < cov[Z,Z; P]) (zw : cov[Z,W; P] ≠ 0) (b : ℝ) :
    let p := cov[Z,W; P] / cov[Z,Z; P]
    let v := W - p • Z
    let y := b • W + U
    cov[Z,v; P] = 0 ∧ cov[Z,y; P] / cov[Z,W; P] = b ∧
    cov[v,v; P] = cov[W,W; P] - cov[Z,W; P]^2 / cov[Z,Z; P] ∧
    cov[v,U; P] = cov[W,y; P] - b * cov[W,W; P] := by
  intro p v y
  have h := hz.const_smul p
  have e : cov[Z,v; P] = 0 := by
    rw [show v = W - p • Z from rfl,covariance_sub_right hz hw h,covariance_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ zz.ne').symm
  refine ⟨e,?_,?_,?_⟩
  · rw [show y = b • W + U from rfl,covariance_add_right hz (hw.const_smul b) hu,
      covariance_smul_right,zu,add_zero,mul_div_cancel_right₀ _ zw]
  · have hv : MemLp v 2 P := hw.sub h
    rw [covariance_sub_left hw h hv,covariance_smul_left,e,mul_zero,sub_zero,
      covariance_sub_right hw hw h,covariance_smul_right,covariance_comm W Z]
    unfold p
    ring
  · rw [covariance_sub_left hw h hu,covariance_smul_left,zu,
      covariance_add_right hw (hw.const_smul b) hu,covariance_smul_right]
    ring

theorem bookValues :
    let vv : ℝ := 1 - (0.64:ℝ)^2
    let r := 0.36/vv
    let varEta := 2 - 2*r*0.36 + r^2*vv
    vv = 0.5904 ∧ r = 25/41 ∧ varEta = 73/41 ∧ varEta/2 = 73/82 := by
  norm_num

end
end CausalEconometrics.ControlIV
