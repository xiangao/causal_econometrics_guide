import ProfileInference.KMLimit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Set
variable {Z : Type*} [MeasurableSpace Z]

/-- Under the mean-one target weights, latent times have the
product law T × C. The observed times need not be independent of W. -/
structure Model (P : Measure Z) (T C : Measure ℝ) (X Y W : Z → ℝ) : Prop where
  time : Measurable X
  censor : Measurable Y
  weight : Measurable W
  int : Integrable W P
  nonneg : ∀ z, 0 ≤ W z
  start : ∀ z, 0 ≤ min (X z) (Y z)
  joint : (P.withDensity (fun z => ENNReal.ofReal (W z))).map
    (fun z => (X z,Y z)) = T.prod C

def exitTime (X Y : Z → ℝ) (z : Z) := min (X z) (Y z)
def status (X Y : Z → ℝ) (z : Z) := decide (X z ≤ Y z)
def F (T : Measure ℝ) := law T id (fun _ => 1)
def pre (C : Measure ℝ) (t : ℝ) := C.real (Ici t)
def follow (C : Measure ℝ) (τ t : ℝ) := pre C (min t τ)

variable {P : Measure Z} {T C : Measure ℝ} {X Y W : Z → ℝ}

theorem Model.average (h : Model P T C X Y W) (f : ℝ × ℝ → ℝ) (m : Measurable f) :
    (∫ z, W z*f (X z,Y z) ∂P) = ∫ z, f z ∂T.prod C := by
  have j : Measurable (fun z => (X z,Y z)) := h.time.prodMk h.censor
  rw [← h.joint,integral_map j.aemeasurable m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul h.weight.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.nonneg _),smul_eq_mul]

variable [IsProbabilityMeasure T] [IsProbabilityMeasure C]

theorem Model.total (h : Model P T C X Y W) : ∫ z, W z ∂P = 1 := by
  simpa using h.average (fun _ => 1) measurable_const

theorem anti : Antitone (pre C) := fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)

theorem complement (t : ℝ) : 1-F T t false = pre T t := by
  have e : F T t false = T.real (Iio t) :=
    (integral_indicator_const (μ := T) (1:ℝ) measurableSet_Iio).trans (by simp)
  rw [e,pre,← compl_Iio,probReal_compl_eq_one_sub measurableSet_Iio]

theorem survivalAt (t : ℝ) : 1-F T t true = T.real (Ioi t) := by
  have e : F T t true = T.real (Iic t) :=
    (integral_indicator_const (μ := T) (1:ℝ) measurableSet_Iic).trans (by simp)
  rw [e,← compl_Iic,probReal_compl_eq_one_sub measurableSet_Iic]

theorem Model.risk (h : Model P T C X Y W) (t : ℝ) :
    1-law P (exitTime X Y) W t false = (1-F T t false)*pre C t := by
  let f := ((Ici t) ×ˢ (Ici t)).indicator (fun _ => (1:ℝ))
  have m : Measurable f := measurable_const.indicator (measurableSet_Ici.prod measurableSet_Ici)
  have e (z) : W z - count (exitTime X Y z) (W z) t false = W z * f (X z,Y z) := by
    by_cases a : t ≤ exitTime X Y z
    · simp [count,f,a.not_gt,show t ≤ X z ∧ t ≤ Y z from le_min_iff.mp a]
    have j : ¬ (t ≤ X z ∧ t ≤ Y z) := mt le_min_iff.mpr a
    simp [count,f,lt_of_not_ge a,j]
  rw [complement,← h.total,law,← integral_sub h.int (markInt (show Measurable (exitTime X Y) from h.time.min h.censor) h.int _ _)]
  simp_rw [e]
  rw [h.average f m]
  unfold f
  rw [integral_indicator_const (μ := T.prod C) (1:ℝ) (measurableSet_Ici.prod measurableSet_Ici)]
  simp only [pre,smul_eq_mul,mul_one,measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]

end
end CausalEconometrics.KM
