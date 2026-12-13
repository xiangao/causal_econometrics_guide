import ProfileInference.LMTPPath

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

def middle (h : History) := if h.2.1 then h.1.2 else -h.1.2

def loading (h : History) :=
  (if h.2 = (true,true) then 2*(follow true h.1)⁻¹ else 0) -
  (if h.2 = (false,false) then 2*(follow false h.1)⁻¹ else 0)

@[fun_prop]
theorem middleMeas : Measurable middle :=
  Measurable.ite (measurableSet_eq_fun (by fun_prop) measurable_const) (by fun_prop) (by fun_prop)

@[fun_prop]
theorem loadingMeas : Measurable loading := by
  unfold loading
  simp_rw [inverse]
  unfold second
  exact (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (by fun_prop) measurable_const).sub
    (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (by fun_prop) measurable_const)

theorem middleZero (x : Covariates) : mix middle x = 0 := by
  simp [mix,Fintype.sum_prod_type,middle,mass]
  ring

theorem middleMoment (x : Covariates) : mix (fun h => middle h ^ 2) x = x.2^2 := by
  simp [mix,Fintype.sum_prod_type,middle,mass]
  ring

theorem loadingMoment (x : Covariates) :
    mix (fun h => loading h ^ 2) x =
      2 * ((follow true x)⁻¹ + (follow false x)⁻¹) := by
  have h (a : Bool) : mass (x,a,a) = follow a x / 2 := by cases a <;> rfl
  have e (a : Bool) : mass (x,a,a) * (2*(follow a x)⁻¹)^2 = 2*(follow a x)⁻¹ := by
    have hp := followPos a x
    rw [h]; field_simp
  simp [mix,Fintype.sum_prod_type,loading,e,mul_add]

theorem middleLp : MemLp middle 2 histories := by
  rw [memLp_two_iff_integrable_sq middleMeas.aestronglyMeasurable]
  apply nonnegativeInt _ (by fun_prop) (fun _ => sq_nonneg _)
  rw [show mix (fun h => middle h ^ 2) = fun x => x.2^2 from funext middleMoment]
  exact (IsGaussian.memLp_two_id (μ := normal)).integrable_sq.comp_snd _

theorem loadingLp : MemLp loading 2 histories := by
  rw [memLp_two_iff_integrable_sq loadingMeas.aestronglyMeasurable]
  apply nonnegativeInt _ (by fun_prop) (fun _ => sq_nonneg _)
  rw [funext loadingMoment]
  exact ((inverseInt true).add (inverseInt false)).const_mul _

theorem middleMean : ∫ h, middle h ∂histories = 0 := by
  rw [historyMean (middleLp.integrable (by norm_num))]
  simp [middleZero]

theorem middleSquare : ∫ h, middle h ^ 2 ∂histories = 1 := by
  rw [historyMean middleLp.integrable_sq,funext middleMoment,shockSquare]

theorem loadingSquare :
    ∫ h, loading h ^ 2 ∂histories = 2*(invMean true + invMean false) := by
  rw [historyMean loadingLp.integrable_sq,funext loadingMoment,integral_const_mul,
    integral_add (inverseInt _) (inverseInt _),meanInverse,meanInverse]

end
end CausalEconometrics.LMTP
