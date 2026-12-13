import ProfileInference.BARTGamma

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

namespace Scale

variable {a b : ℝ}

theorem raiseShape (ha : 0 < a) (hb : 0 < b) (t : ℝ) (ht : t ≠ 0) :
    gammaPDFReal a b t * t = a / b * gammaPDFReal (a+1) b t := by
  by_cases h : 0 ≤ t
  · simp only [gammaPDFReal,ite_eq_left h,Real.Gamma_add_one ha.ne',
      Real.rpow_add_one hb.ne',add_sub_cancel_right,Real.rpow_sub_one ht]
    field_simp
  simp [gammaPDFReal,h]

theorem gammaMean (ha : 0 < a) (hb : 0 < b) :
    (∫ t, t ∂gammaMeasure a b) = a/b := by
  have h : 0 < a+1 := by positivity
  have := isProbabilityMeasure_gammaMeasure h hb
  have e : (∫ t, (1 : ℝ) ∂gammaMeasure (a+1) b) = 1 := by simp
  rw [BART.Noise.gammaIntegral h hb] at e
  simp only [mul_one] at e
  rw [BART.Noise.gammaIntegral ha hb]
  conv_rhs => rw [← mul_one (a/b),← e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
  exact raiseShape ha hb t ht

theorem gammaReciprocal (ha : 1 < a) (hb : 0 < b) :
    (∫ t, t⁻¹ ∂gammaMeasure a b) = b/(a-1) := by
  have h := sub_pos.mpr ha
  have := isProbabilityMeasure_gammaMeasure h hb
  have e : (∫ t, (1 : ℝ) ∂gammaMeasure (a-1) b) = 1 := by simp
  rw [BART.Noise.gammaIntegral h hb] at e
  simp only [mul_one] at e
  rw [BART.Noise.gammaIntegral (by linarith : 0 < a) hb]
  conv_rhs => rw [← mul_one (b/(a-1)),← e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
  have k := raiseShape h hb t ht
  rw [sub_add_cancel] at k
  rw [e]
  field_simp at k ⊢
  linarith

/-- In the package the sum of squares divides by the current leaf
variance. In units of the base variance this multiplies S by old. -/
def step (S old g : ℝ) := g / ((1 + old*S)/2)

theorem packageSS {J : Type} [Fintype J] (u : J → ℝ) (v d : ℝ) :
    (∑ j, u j ^ 2 / (v / d)) = d * ∑ j, u j ^ 2 / v := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_div_eq_mul_div]
  ring

theorem nextReciprocal (ha : 1 < a) (S old : ℝ) :
    (∫ g, (step S old g)⁻¹ ∂gammaMeasure a 1) =
      (1 + old*S) / (2*(a-1)) := by
  simp only [step,inv_div]
  simp only [div_eq_mul_inv]
  rw [integral_const_mul,gammaReciprocal ha one_pos]
  rw [mul_inv]
  ring

theorem marginalReciprocal (ha : 1 < a) (hb : 0 < b) (S : ℝ) :
    (∫ d, ∫ g, (step S d g)⁻¹ ∂gammaMeasure a 1 ∂gammaMeasure a b) =
      (1 + (a/b)*S) / (2*(a-1)) := by
  have hp : 0 < a := by linarith
  have := isProbabilityMeasure_gammaMeasure hp hb
  have hi : Integrable (fun t => t) (gammaMeasure a b) := by
    by_contra h
    exact (div_pos hp hb).ne' ((gammaMean hp hb).symm.trans (integral_undef h))
  simp_rw [nextReciprocal ha]
  rw [integral_div,integral_add (integrable_const _) (hi.mul_const S),integral_mul_const,
    gammaMean hp hb,integral_const,probReal_univ,one_smul]

/-- The reciprocal moment changes under one transition at fixed leaves,
except at S=0 or S=2a-1. No stationarity claim at the exceptions. -/
theorem notInvariant (ha : 1 < a) {S : ℝ} (hs : 0 < S) (he : S ≠ 2*a-1) :
    let μ := gammaMeasure a ((1+S)/2)
    (∫ d, ∫ g, (step S d g)⁻¹ ∂gammaMeasure a 1 ∂μ) ≠ ∫ d, d⁻¹ ∂μ := by
  intro μ
  have hb : 0 < (1+S)/2 := by positivity
  unfold μ
  rw [marginalReciprocal ha hb,gammaReciprocal ha hb]
  intro eq
  have := sub_pos.mpr ha
  field_simp at eq
  apply he
  apply mul_left_cancel₀ hs.ne'
  nlinarith

end Scale

end
end CausalEconometrics.BCF
