import ProfileInference.LTMLELoadings
import ProfileInference.LTMLEMoments

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

theorem earlyMoment (x : Covariates) :
    mix (fun h => early h ^ 2) x = shock true x + shock false x := by
  rw [group _ _ (by intro; rfl)]
  have e (a : Bool) : action a x.1 * ((action a x.1)⁻¹ * x.2)^2 = shock a x := by
    have p := pos a x.1
    unfold shock
    field_simp
  simp only [early,Bool.false_eq_true, ↓reduceIte,neg_mul,neg_sq,e]

theorem earlyLp : MemLp early 2 histories := by
  rw [memLp_two_iff_integrable_sq earlyMeas.aestronglyMeasurable]
  apply nonnegativeInt _ (by fun_prop) (fun _ => sq_nonneg _)
  rw [funext earlyMoment]
  exact (shockInt _).add (shockInt _)

theorem loadingLp : MemLp loading 2 histories := by
  rw [memLp_two_iff_integrable_sq loadingMeas.aestronglyMeasurable]
  apply nonnegativeInt _ (by fun_prop) (fun _ => sq_nonneg _)
  rw [funext loadMoment]
  exact (jointInt _).add (jointInt _)

theorem earlyMean : ∫ h, early h ∂histories = 0 := by
  rw [historyMean (earlyLp.integrable (by norm_num))]
  simp [earlyZero]

theorem earlySquare :
    ∫ h, early h ^ 2 ∂histories = firstMoment true + firstMoment false := by
  rw [historyMean earlyLp.integrable_sq,funext earlyMoment,
    integral_add (shockInt _) (shockInt _),shockMean,shockMean]

theorem loadingSquare :
    ∫ h, loading h ^ 2 ∂histories = lastMoment true + lastMoment false := by
  rw [historyMean loadingLp.integrable_sq,funext loadMoment,
    integral_add (jointInt _) (jointInt _),jointMean,jointMean]

end
end CausalEconometrics.LTMLE
