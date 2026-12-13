import ProfileInference.DoseWindow

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

abbrev Surface := ℝ → ℝ → ℝ
/-- F d g assigns dose d to the group choosing g. -/
def surface (F : Surface) : Study Unit where
  K := Kernel.const ℝ (Measure.dirac ())
  markov := inferInstance
  pre := fun _ => 0
  post := fun d z => F d z.1

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F H : Surface}

theorem surfacePath (F : Surface) (d : ℝ) : (surface F).path d = F d := by
  ext g
  simp [Study.path,Study.change,surface]

theorem surfaceOwn (F : Surface) (g : ℝ) : (surface F).own g = F g g := by
  rw [Study.own,surfacePath]

theorem surfaceGain (F : Surface) (d g : ℝ) : (surface F).att d g = F d g - F 0 g := by
  rw [Study.att,surfacePath,surfacePath]

omit [IsProbabilityMeasure μ] in
theorem surfaceATE (F : Surface) (d : ℝ) (hz : ∀ g, F 0 g = 0) :
    (surface F).ate μ d = treated μ (F d) := by
  simp only [Study.ate,treated,surfaceGain,hz,sub_zero]

omit [IsProbabilityMeasure μ] in
theorem surfacePT (hz : ∀ g, F 0 g = 0) : (surface F).parallel μ := by
  filter_upwards with g
  rw [surfacePath,surfaceOwn,hz,hz]

theorem surfaceRegular (hm : Measurable (fun g => F g g))
    (ha : Integrable (fun g => F g g) μ) (hf : ∀ d, Integrable (F d) μ) :
    (surface F).Regular μ := by
  have lift (f : ℝ → ℝ) (h : Integrable f μ) :
      Integrable (fun z : ℝ × Unit => f z.1) (μ ⊗ₘ (surface F).K) := by
    rw [← Measure.fst_compProd μ (surface F).K] at h
    exact h.comp_measurable measurable_fst
  constructor
  · exact measurable_fst.prodMk (measurable_const.prodMk (hm.comp measurable_fst))
  · unfold Study.realized Study.change
    simpa only [surface,sub_zero] using lift _ ha
  · intro d
    unfold Study.change
    simpa only [surface,sub_zero] using lift _ (hf d)

theorem surfaceLaw (e : ∀ᵐ g ∂μ, F g g = H g g) :
    (surface F).law μ = (surface H).law μ := by
  have q : ∀ᵐ g ∂(μ ⊗ₘ (surface F).K).fst, F g g = H g g := by
    rw [Measure.fst_compProd]; exact e
  have h : ∀ᵐ z ∂μ ⊗ₘ (surface F).K, F z.1 z.1 = H z.1 z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable q
  change (μ ⊗ₘ (surface F).K).map (surface F).record =
    (μ ⊗ₘ (surface F).K).map (surface H).record
  apply Measure.map_congr
  filter_upwards [h] with z hz
  simp [Study.record,surface,hz]

end
end CausalEconometrics.ContinuousDiD
