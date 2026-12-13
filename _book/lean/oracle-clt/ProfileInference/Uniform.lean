import ProfileInference.Thousand

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {B : ℕ}

/-- Integrate the lower tail of the pivot at a threshold computed from the refits. -/
theorem thresholdProbability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {f : (Fin B → ℝ) → ℝ} (mf : Measurable f) :
    (reference B μ).real {z | z.1 < f z.2} =
      ∫ x, μ.real (Iio (f x)) ∂Measure.pi (fun _ : Fin B => μ) := by
  let E := {z : ℝ × (Fin B → ℝ) | z.1 < f z.2}
  have me : MeasurableSet E := measurableSet_lt measurable_fst (mf.comp measurable_snd)
  have hi : Integrable (E.indicator (1 : ℝ × (Fin B → ℝ) → ℝ)) (reference B μ) :=
    (integrable_const _).indicator me
  rw [← integral_indicator_one me,reference,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_indicator_one (s := Iio (f x)) measurableSet_Iio

/-- A continuous symmetric reference law with a linear distribution
function on its support. The support has length one. -/
def uniformError : Measure ℝ := volume.restrict (Icc (-1/2) (1/2))

instance uniformProb : IsProbabilityMeasure uniformError := by
  constructor
  rw [uniformError,Measure.restrict_apply_univ,Real.volume_Icc]
  norm_num

instance uniformAtomless : NullSingletonClass uniformError := by
  unfold uniformError
  infer_instance

theorem uniformTail {t : ℝ} (ht : t ∈ Icc (-1/2:ℝ) (1/2)) :
    uniformError.real (Iio t) = t + 1/2 := by
  have eq : Iio t ∩ Icc (-1/2:ℝ) (1/2) = Ico (-1/2) t := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,le_trans h.2.le ht.2⟩⟩
  rw [uniformError,measureReal_restrict_apply measurableSet_Iio,eq,measureReal_def,
    Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
  ring

theorem uniformMiss {i j : Fin B} {r : ℝ} (ij : i ≤ j) (hr : r ∈ Icc (0:ℝ) 1) :
    miss uniformError i j r =
      (1-r) * ((i.val+1:ℝ)/(B+1)) + r * ((j.val+1:ℝ)/(B+1)) := by
  let M := Measure.pi (fun _ : Fin B => uniformError)
  have supported : ∀ᵐ x ∂M, ∀ k, x k ∈ Icc (-1/2:ℝ) (1/2) := by
    refine ae_all_iff.mpr fun k => ?_
    exact (measurePreserving_eval (fun _ : Fin B => uniformError) k).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
  let F := fun k x => uniformError.real (Iio (order (B := B) k x))
  have integr (k) : Integrable (F k) M := by
    have eq : F k =ᵐ[M] fun x => order k x + 1/2 := by
      filter_upwards [supported] with x hx
      exact uniformTail (hx _)
    apply Integrable.of_bound (((continuousOrder k).add continuous_const).aestronglyMeasurable.congr
      eq.symm) 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F k x from measureReal_nonneg)]
    exact measureReal_le_one
  rw [miss,thresholdProbability _ (continuousBlend i j r).measurable,
    ← rankProbability uniformError i,← rankProbability uniformError j,
    thresholdProbability _ (continuousOrder i).measurable,
    thresholdProbability _ (continuousOrder j).measurable,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((integr i).const_mul _) ((integr j).const_mul _)]
  apply integral_congr_ae
  filter_upwards [supported] with x hx
  have hi : order i x ∈ Icc (-1/2:ℝ) (1/2) := hx _
  have hj : order j x ∈ Icc (-1/2:ℝ) (1/2) := hx _
  have hb := blendBounds ij hr x
  have hh : blend i j r x ∈ Icc (-1/2:ℝ) (1/2) := ⟨hi.1.trans hb.1,hb.2.trans hj.2⟩
  simp only [F,uniformTail hh,uniformTail hi,uniformTail hj]
  unfold blend
  ring

theorem betweenThresholds (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {f g : (Fin B → ℝ) → ℝ} (mf : Measurable f) (mg : Measurable g) (fg : ∀ x, f x ≤ g x) :
    (reference B μ).real {z | f z.2 ≤ z.1 ∧ z.1 ≤ g z.2} =
      (reference B μ).real {z | z.1 < g z.2} - (reference B μ).real {z | z.1 < f z.2} := by
  have sub : {z : ℝ × (Fin B → ℝ) | z.1 < f z.2} ⊆ {z | z.1 < g z.2} :=
    fun z h => lt_of_lt_of_le h (fg _)
  rw [← measureReal_sdiff sub (measurableSet_lt measurable_fst (mf.comp measurable_snd))]
  have nt : ∀ᵐ z ∂reference B μ, z.1 ≠ g z.2 := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact noTie μ _ mg
  apply measureReal_congr
  filter_upwards [nt] with z hz
  change (f z.2 ≤ z.1 ∧ z.1 ≤ g z.2) ↔ (z.1 < g z.2 ∧ ¬ z.1 < f z.2)
  grind

/-- The exact coverage in the symmetric uniform reference experiment
is strictly below 95 percent even though the pivot and refits are iid. -/
theorem uniformPoint :
    (reference 1000 uniformError).real
      {z | type7 (1/40) z.2 ≤ z.1 ∧ z.1 ≤ type7 (39/40) z.2} = 18981/20020 ∧
    (18981/20020:ℝ) < 95/100 := by
  refine ⟨?_,by norm_num⟩
  simp_rw [chapterLower,chapterUpper]
  have lo : (24 : Fin 1000) ≤ 25 := by decide
  have hi := Fin.rev_le_rev.mpr lo
  have a : (39/40:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have b : (1-39/40:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  have fg (x : Fin 1000 → ℝ) : blend 24 25 (39/40) x ≤ blend (25:Fin 1000).rev (24:Fin 1000).rev (1-39/40) x :=
    (blendBounds lo a x).2.trans ((orderMono _ (by decide : (25:Fin 1000) ≤ (25:Fin 1000).rev)).trans
      (blendBounds hi b x).1)
  rw [betweenThresholds _ (continuousBlend _ _ _).measurable
    (continuousBlend _ _ _).measurable fg]
  exact (congrArg₂ (· - ·) (uniformMiss hi b) (uniformMiss lo a)).trans (by norm_num)

end
end CausalEconometrics.Bootstrap
