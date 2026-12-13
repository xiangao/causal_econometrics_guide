module
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

structure Noise where
  ν : ℝ
  scale : ℝ
  dfPos : 0 < ν
  scalePos : 0 < scale

namespace Noise
variable (N : Noise) (n : ℕ)

def shape := (N.ν + n)/2
def base := N.ν * N.scale
def reference := gammaMeasure (N.shape n) (N.base/2)
def chi := gammaMeasure (N.shape n) (1/2)
def conditional (r : ℝ) := gammaMeasure (N.shape n) ((N.base+r)/2)

theorem shapePos : 0 < N.shape n := by
  have := N.dfPos
  unfold shape
  positivity

theorem basePos : 0 < N.base := mul_pos N.dfPos N.scalePos

instance : IsProbabilityMeasure (N.reference n) :=
  isProbabilityMeasure_gammaMeasure (N.shapePos n) (half_pos N.basePos)

instance : IsProbabilityMeasure (N.chi n) :=
  isProbabilityMeasure_gammaMeasure (N.shapePos n) (by norm_num)

theorem gammaIntegral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    ∫ t, f t ∂gammaMeasure a b = ∫ t, gammaPDFReal a b t * f t := by
  unfold gammaMeasure gammaPDF
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaPDFReal _ _).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hb _)]

/-- The Gaussian normalization contributes t^(n/2) for precision t.
Absorb it into the shape of the reference law for the joint posterior. -/
def multiplier := ((N.base/2) ^ (N.ν/2) / Real.Gamma (N.ν/2)) /
    ((N.base/2) ^ (N.shape n) / Real.Gamma (N.shape n))

theorem multiplierPos : 0 < N.multiplier n := by
  have := N.basePos
  have := N.dfPos
  have := N.shapePos n
  unfold multiplier
  positivity

theorem absorb (f : ℝ → ℝ) :
    (∫ t, t ^ ((n : ℝ)/2) * f t ∂gammaMeasure (N.ν/2) (N.base/2)) =
      N.multiplier n * ∫ t, f t ∂N.reference n := by
  have hb := half_pos N.basePos
  have ha := N.shapePos n
  rw [gammaIntegral (half_pos N.dfPos) hb,reference,gammaIntegral ha hb,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
  by_cases h : 0 ≤ t
  · have e : N.shape n - 1 = N.ν/2 - 1 + (n : ℝ)/2 := by unfold shape; ring
    have p : 0 < (N.base/2) ^ (N.shape n) / Real.Gamma (N.shape n) := by positivity
    simp only [gammaPDFReal,ite_eq_left h,e,Real.rpow_add (lt_of_le_of_ne h (Ne.symm ht)),multiplier]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ p.ne']
    ring
  simp [gammaPDFReal,h]

def prec (t : ℝ) := if 0 < t then t else 1

theorem precPos (t : ℝ) : 0 < prec t := by unfold prec; split <;> first | assumption | norm_num

@[fun_prop]
theorem measurable_prec : Measurable prec :=
  Measurable.ite measurableSet_Ioi measurable_id measurable_const

def kernel (r t : ℝ) := Real.exp (-(prec t)*r/2)

theorem kernelBound {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : kernel r t ∈ Set.Icc 0 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (precPos t).le) hr) (by norm_num))⟩

def factor (r : ℝ) := (N.base/2) ^ N.shape n / ((N.base+r)/2) ^ N.shape n

theorem tilt {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    (∫ t, kernel r t * f t ∂N.reference n) =
      N.factor n r * ∫ t, f t ∂N.conditional n r := by
  have hb := N.basePos
  have ha := N.shapePos n
  have hp : 0 < (N.base+r)/2 := by positivity
  rw [reference,conditional,gammaIntegral ha (half_pos hb),gammaIntegral ha hp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 from by simp [ae_iff]] with t ht
  by_cases h : 0 ≤ t
  · have e : -((N.base+r)/2*t) = -(N.base/2*t) + -t*r/2 := by ring
    simp only [gammaPDFReal,ite_eq_left h,kernel,prec,ite_eq_left (lt_of_le_of_ne h (Ne.symm ht)),
      e,Real.exp_add,factor]
    have p := Real.rpow_pos_of_pos hp (N.shape n)
    field_simp
  simp [gammaPDFReal,h]

theorem chiDraw {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) :
    (∫ x, f (x/(N.base+r)) ∂N.chi n) = ∫ t, f t ∂N.conditional n r := by
  have hc := add_pos_of_pos_of_nonneg N.basePos hr
  have ha := N.shapePos n
  rw [chi,conditional,gammaIntegral ha (by norm_num),gammaIntegral ha (half_pos hc)]
  let g := fun x => gammaPDFReal (N.shape n) (1/2) x * f (x/(N.base+r))
  have e := Measure.integral_comp_mul_left g (N.base+r)
  rw [abs_of_pos (inv_pos.mpr hc),smul_eq_mul] at e
  change (∫ x, g x) = _
  rw [← mul_inv_cancel_left₀ hc.ne' (∫ x, g x),← e,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold g
  rw [mul_div_cancel_left₀ _ hc.ne']
  by_cases h : 0 ≤ t
  · rw [gammaPDFReal,ite_eq_left (mul_nonneg hc.le h),gammaPDFReal,ite_eq_left h,
      Real.mul_rpow hc.le h,Real.rpow_sub_one hc.ne',
      show (N.base+r)/2 = (1/2)*(N.base+r) by ring,Real.mul_rpow (by norm_num) hc.le,
      mul_assoc (1/2 : ℝ)]
    field_simp
  simp [gammaPDFReal,h,not_le.mpr (mul_neg_of_pos_of_neg hc (not_le.mp h))]

end Noise

end
end CausalEconometrics.BART
