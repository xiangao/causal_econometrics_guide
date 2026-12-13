import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

open Set

def normal := gaussianReal 0 1
def tail (x : ℝ) := normal.real (Ioi x)

theorem tailNonneg (x : ℝ) : 0 ≤ tail x := measureReal_nonneg

theorem tailAnti : Antitone tail := by
  intro a b h
  exact measureReal_mono (Ioi_subset_Ioi h) (measure_ne_top (gaussianReal 0 1) _)

theorem reflect (x : ℝ) : normal.real (Iio x) = tail (-x) := by
  have h : Measure.map (fun z : ℝ => -z) normal = normal := by
    simp [normal,gaussianReal_map_neg]
  have he : (fun z : ℝ => -z) ⁻¹' Iio x = Ioi (-x) := by
    ext z
    simp
  unfold tail
  rw [measureReal_def, ← h, Measure.map_apply (by fun_prop) measurableSet_Iio, he]
  rw [h]
  rfl

theorem complementary (x : ℝ) : tail (-x) + tail x = 1 := by
  let : NullSingletonClass normal := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [← reflect x, measureReal_congr Iio_ae_eq_Iic]
  have h : normal.real (Ioi x) = 1 - normal.real (Iic x) := by
    have e := measureReal_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := x))
    simpa [normal] using e
  unfold tail
  rw [h]
  ring

theorem half : tail 0 = 1 / 2 := by
  have h := complementary 0
  rw [neg_zero] at h
  linarith

theorem shifted (x d : ℝ) :
    tail (x + d) = ∫ z in Ioi x, gaussianPDFReal (-d) 1 z := by
  have he : (fun z : ℝ => z - d) ⁻¹' Ioi x = Ioi (x+d) := by
    ext z
    simp
  rw [tail,normal,measureReal_def,← he,← Measure.map_apply (by fun_prop) measurableSet_Ioi,
    gaussianReal_map_sub_const, zero_sub,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

def ratio (d z : ℝ) := Real.exp (-d*z - d^2/2)

theorem shiftDensity (d z : ℝ) :
    gaussianPDFReal (-d) 1 z = ratio d z * gaussianPDFReal 0 1 z := by
  simp only [gaussianPDFReal,ratio,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

theorem ratioAnti {d : ℝ} (hd : 0 ≤ d) : Antitone (ratio d) := by
  intro x z h
  apply Real.exp_le_exp.mpr
  nlinarith

theorem tailSplit {x c : ℝ} (h : x ≤ c) (d : ℝ) :
    tail (x+d) = (∫ z in Ioc x c, gaussianPDFReal (-d) 1 z) + tail (c+d) := by
  rw [shifted, shifted c, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrable_gaussianPDFReal _ _).integrableOn (integrable_gaussianPDFReal _ _).integrableOn,
    Ioc_union_Ioi_eq_Ioi h]

/-- Moving both thresholds right contracts the conditional upper tail.
Compare the density ratio on either side of the higher threshold. -/
theorem tailRatio {x c d : ℝ} (h : x ≤ c) (hd : 0 ≤ d) :
    tail (c+d) * tail x ≤ tail c * tail (x+d) := by
  have up : tail (c+d) ≤ ratio d c * tail c := by
    rw [shifted, ← add_zero c] -- zero shift in the reference density
    have e : tail (c+0) = ∫ z in Ioi c, gaussianPDFReal 0 1 z := by
      simpa using shifted c 0
    rw [e, ← integral_const_mul]
    simp only [add_zero]
    apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn measurableSet_Ioi
    intro z hz
    rw [shiftDensity]
    exact mul_le_mul_of_nonneg_right (ratioAnti hd (le_of_lt hz)) (gaussianPDFReal_nonneg _ _ _)
  have lo : ratio d c * (tail x - tail c) ≤ tail (x+d) - tail (c+d) := by
    have s : tail x - tail c = ∫ z in Ioc x c, gaussianPDFReal 0 1 z := by
      simpa using sub_eq_of_eq_add (tailSplit h 0)
    rw [s, tailSplit h d, add_sub_cancel_right, ← integral_const_mul]
    apply setIntegral_mono_on ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn
      (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Ioc
    intro z hz
    rw [shiftDensity]
    exact mul_le_mul_of_nonneg_right (ratioAnti hd hz.2) (gaussianPDFReal_nonneg _ _ _)
  nlinarith only [mul_le_mul_of_nonneg_right up (sub_nonneg.mpr (tailAnti h)),
    mul_le_mul_of_nonneg_left lo (tailNonneg c)]

end
end CausalEconometrics.Honest
