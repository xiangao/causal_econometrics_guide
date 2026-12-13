import ProfileInference.HonestCoverage

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

open Set

theorem densityAnti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith

theorem densityBound {x : ℝ} (hx : 0 ≤ x) : x * gaussianPDFReal 0 1 x ≤ 1/2 := by
  have hi := setIntegral_mono_on (μ := volume) (s := Set.Ioc 0 x)
    (f := fun _ => gaussianPDFReal 0 1 x) (g := gaussianPDFReal 0 1)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (integrable_gaussianPDFReal _ _).integrableOn
    measurableSet_Ioc (fun _ h => densityAnti h.1.le h.2)
  rw [setIntegral_const, Real.volume_real_Ioc,sub_zero,max_eq_left hx,smul_eq_mul,
      ← intervalIntegral.integral_of_le hx, ← slice, half] at hi
  linarith [tailNonneg x]

/-- Uniform in x. No upper bound on M divided by the standard error. -/
theorem scaleError {x e : ℝ} (hx : 0 ≤ x) (he : 0 ≤ e) :
    tail x - tail (x*(1+e)) ≤ e/2 := by
  have h : x ≤ x*(1+e) := by nlinarith
  have hi := setIntegral_mono_on (μ := volume) (s := Set.Ioc x (x*(1+e)))
    (g := fun _ => gaussianPDFReal 0 1 x) (f := gaussianPDFReal 0 1)
    (integrable_gaussianPDFReal _ _).integrableOn (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    measurableSet_Ioc (fun _ h => densityAnti hx h.1.le)
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul,
    ← intervalIntegral.integral_of_le h, ← slice] at hi
  linarith [mul_le_mul_of_nonneg_left (densityBound hx) he]

def inflated (a e : ℝ) := a + (1+a)*e

variable {s M e a k L c : ℝ}

theorem inflatedPos (h : Sizes a k) (he : 0 ≤ e) : 0 < inflated a e := by
  have := h.first.trans h.order
  unfold inflated
  positivity

theorem scaledCritical (D : Study) (h : Sizes a k) (hm : 0 ≤ M) (hs : 0 < s)
    (he : 0 ≤ e) (ok : s ≤ D.scale*(1+e))
    (hL : tail L ≤ k/2) (hc : calibrated a k (M/D.largest) L c) :
    tail (D.scale*c/s) ≤ inflated a e * tail (-(M/s)) := by
  have ha := (h.first.trans h.order).le
  have hp := (criticalBounds h (D.widths hm).1 hL hc).1
  have sz := criticalSize h (D.widths hm).1 hL hc (D.widths hm).2
  have pos := D.scalePos
  have hu : c ≤ D.scale*c/s*(1+e) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ok hp]
  have hv : M/D.scale ≤ M/s*(1+e) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ok hm]
  have av : tail (-(M/D.scale)) ≤ tail (-(M/s)) + e/2 := by
    linarith [scaleError (div_nonneg hm hs.le) he, tailAnti hv, complementary (M/s),
      complementary (M/D.scale)]
  have big : 1/2 ≤ tail (-(M/s)) :=
    half.symm.le.trans (tailAnti (neg_nonpos.mpr (div_nonneg hm hs.le)))
  unfold inflated
  linarith [scaleError (div_nonneg (mul_nonneg pos.le hp) hs.le) he, tailAnti hu,
    mul_le_mul_of_nonneg_left av ha,
    mul_le_mul_of_nonneg_left big (show 0 ≤ (1+a)*e by positivity)]

end
end CausalEconometrics.Honest
