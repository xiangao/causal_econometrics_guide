import ProfileInference.ForestRates
import ProfileInference.PLRTarget

/-! A positive population slope stays uniformly attenuated when the
outcome learner is sufficiently accurate. Both fitted functions here
are held fixed while integrating over a fresh subject. -/

open MeasureTheory
namespace CausalEconometrics.Forest
open PLR
noncomputable section

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {x : Z → Profile} (A Y : Regression μ x) {q f : Profile → ℝ}

def moment (q f : Profile → ℝ) := ∫ z, working A Y q f z ∂μ

theorem momentChange (g : Fit q) (h : Fit f) :
    moment A Y q f = (∫ z, product A Y z ∂μ) + ∫ z, change A Y q f z ∂μ := by
  rw [← integral_add ((productLp A Y).integrable (by norm_num))
    ((changeLp A Y g h).integrable (by norm_num))]
  simp [moment,change]

theorem denominator (g : Fit q) : moment A A q q = information A + mse A q := by
  rw [momentChange A A g g,productDrift A A g g]
  simp only [information,mse,pow_two]

theorem oracleOutcome (g : Fit q) (pos : 0 < information A) :
    moment A Y q Y.m / moment A A q q =
      target A Y * information A / (information A + mse A q) := by
  have h : Fit Y.m := ⟨Y.mm,Y.mean⟩
  rw [momentChange A Y g h,productDrift A Y g h,denominator A g,target,
    div_mul_cancel₀ _ pos.ne']
  simp

private theorem slopeBound {d t u v δ : ℝ} (hd : 0 < d) (ht : 0 < t)
    (hδ : 0 < δ) (hu : δ ≤ u) (hv : v ≤ t/2*u) :
    (t*d + v)/(d+u) ≤ t - t/2*δ/(d+δ) := by
  have pu : 0 < u := hδ.trans_le hu
  rw [div_le_iff₀ (by positivity),sub_mul,div_mul_eq_mul_div,
    le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hv (show 0 ≤ d+δ by positivity),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ t*d by positivity)]

/-- The separation also holds for imperfect outcome fits whose
population RMSE is sufficiently small. -/
theorem forestAttenuation (h : Design A) (pos : 0 < information A) (pt : 0 < target A Y) :
    ∃ η γ : ℝ, 0 < η ∧ 0 < γ ∧ ∀ R : Ranger, Fit R.predict → ∀ f : Profile → ℝ,
      Fit f → Real.sqrt (mse Y f) ≤ η →
      moment A Y R.predict f / moment A A R.predict R.predict ≤ target A Y - γ := by
  obtain ⟨δ,pδ,lower⟩ := h.riskFloor
  let t := target A Y
  have h₀ : 0 < t := pt
  refine ⟨t/2 * Real.sqrt δ,t/2*δ/(information A+δ),by positivity,by positivity,?_⟩
  intro R g f hf small
  have le := lower R g
  have nn := (pδ.trans_le le).le
  have bias : (∫ z, change A Y R.predict f z ∂μ) ≤ t/2 * mse A R.predict := by
    refine (le_abs_self _).trans ((productBias A Y g hf).trans ?_)
    have up := small.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt le)
      (show 0 ≤ t/2 by positivity))
    refine (mul_le_mul_of_nonneg_left up (Real.sqrt_nonneg _)).trans ?_
    rw [mul_left_comm, ← sq,Real.sq_sqrt nn]
  rw [momentChange A Y g hf, denominator A g,
    ← div_mul_cancel₀ (∫ z, product A Y z ∂μ) pos.ne']
  exact slopeBound pos pt pδ le bias

end
end CausalEconometrics.Forest
