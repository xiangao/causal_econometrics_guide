import ProfileInference.BCFPrior

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

namespace Scale

variable {a S : ℝ}

theorem nextMean (ha : 0 < a) (S d : ℝ) :
    (∫ g, step S d g ∂gammaMeasure a 1) = a / ((1+d*S)/2) := by
  rw [show step S d = (fun g => g / ((1+d*S)/2)) from rfl,
    integral_div,gammaMean ha one_pos,div_one]

/-- The mean of the next draw lies strictly above its tangent at
d = 1 whenever d is positive and different from one. -/
theorem tangent (hs : 0 < S) {d : ℝ} (hd : 0 < d) (hne : d ≠ 1) :
    1 - S/(1+S)*(d-1) < ((1+S)/2) / ((1+d*S)/2) := by
  have hp : 0 < 1+d*S := by positivity
  have h := mul_pos (sq_pos_of_pos hs) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  field_simp
  nlinarith

theorem exceptionalMean (hs : 0 < S) :
    let a := (1+S)/2
    let μ := gammaMeasure a a
    (∫ d, ∫ g, step S d g ∂gammaMeasure a 1 ∂μ) ≠ ∫ d, d ∂μ := by
  intro a μ
  have hp : 0 < a := by unfold a; positivity
  have : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hp hp
  have m : (∫ d, d ∂μ) = 1 := (gammaMean hp hp).trans (div_self hp.ne')
  let T := fun d => 1 - S/(1+S)*(d-1)
  let F := fun d => a / ((1+d*S)/2)
  have hi : Integrable (fun t => t) μ := by
    by_contra h
    exact one_ne_zero (m.symm.trans (integral_undef h))
  have ht : Integrable T μ := (integrable_const _).sub
    ((hi.sub (integrable_const 1)).const_mul _)
  have et : (∫ d, T d ∂μ) = 1 := by
    unfold T
    have hsub : Integrable (fun t => t-1) μ := hi.sub (integrable_const 1)
    rw [integral_sub (integrable_const _) (hsub.const_mul (S/(1+S))),
      integral_const_mul,integral_sub hi (integrable_const 1),m]
    simp
  simp_rw [nextMean hp,m]
  intro eq
  have hf : Integrable F μ := by
    by_contra h
    exact one_ne_zero (eq.symm.trans (integral_undef h))
  have ne : ∀ᵐ d ∂μ, d ≠ 1 := by
    unfold μ gammaMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (show ∀ᵐ d : ℝ, d ≠ 1 from by simp [ae_iff])
  have hpos : ∀ᵐ d ∂μ, 0 < F d - T d := by
    filter_upwards [BART.Noise.gammaPositive a a,ne] with d hd hd'
    exact sub_pos.mpr (tangent hs hd hd')
  have zero : (∫ d, F d - T d ∂μ) = 0 := by
    rw [integral_sub hf ht,et]
    exact sub_eq_zero.mpr eq
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (hpos.mono fun _ h => h.le) (hf.sub ht)).mp zero
  obtain ⟨d,h₁,h₂⟩ := (hpos.and he).exists
  exact h₁.ne' h₂

/-- One step at fixed leaves must preserve both moments to preserve
the conditional law. For two or more leaves and S > 0 this is impossible. -/
theorem scaleFailure (k : ℕ) (hk : 2 ≤ k) (hs : 0 < S) :
    let a : ℝ := (1+k)/2
    let μ := gammaMeasure a ((1+S)/2)
    ¬ ((∫ d, ∫ g, (step S d g)⁻¹ ∂gammaMeasure a 1 ∂μ) = (∫ d, d⁻¹ ∂μ) ∧
       (∫ d, ∫ g, step S d g ∂gammaMeasure a 1 ∂μ) = ∫ d, d ∂μ) := by
  intro a μ h
  have ha : 1 < a := by
    unfold a
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  by_cases e : S = 2*a-1
  · have r : a = (1+S)/2 := by linarith
    have h' := h.2
    unfold μ at h'
    rw [r] at h'
    exact exceptionalMean hs h'
  exact notInvariant ha hs e h.1

end Scale

end
end CausalEconometrics.BCF
