import ProfileInference.IPTWTilt

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

variable (a b : ℝ) {q c : ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] [(μ.prod ν).IsOpenPosMeasure]

def cellMean (μ ν : Measure ℝ) (a b q c m d : ℝ) :=
  let w := fun z : ℝ × ℝ => r a b q c z.1 z.2
  (∫ z, w z * (m+d*signal z) ∂μ.prod ν)/(∫ z, w z ∂μ.prod ν)

theorem move (hq : 0 < q) (hc : 0 < c)
    (ix : Integrable id μ) (iv : Integrable id ν)
    (mx : (∫ x, x ∂μ) = 0) (mv : (∫ v, v ∂ν) = 0) (m d : ℝ) :
    ∃ gain > 0, cellMean μ ν a b q c m d = m+d*gain := by
  let w := fun z : ℝ × ℝ => r a b q c z.1 z.2
  have pos (z) : 0 < w z := (bounds hq (probPos _ _ _ _) hc).1
  have cont : Continuous w := by unfold w r keep prob; fun_prop
  have bd : ∀ᵐ z ∂μ.prod ν, ‖w z‖ ≤ 1 :=
    Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (pos z).le]
      exact min_le_left _ _
  have iw : Integrable w (μ.prod ν) := Integrable.of_bound cont.aestronglyMeasurable 1 bd
  have den := integral_pos_of_integrable_nonneg_ne_zero cont iw
    (fun z => (pos z).le) (pos (0,0)).ne'
  have si : Integrable signal (μ.prod ν) :=
    ((ix.comp_fst ν).const_mul _).add ((iv.comp_snd μ).const_mul _)
  have wi := si.bdd_mul cont.aestronglyMeasurable bd
  refine ⟨_,div_pos (positiveTilt a b hq hc ix iv mx mv) den,?_⟩
  change (∫ z, w z * (m+d*signal z) ∂μ.prod ν)/(∫ z, w z ∂μ.prod ν) =
    m+d*((∫ z, w z * signal z ∂μ.prod ν)/(∫ z, w z ∂μ.prod ν))
  simp_rw [show ∀ z, w z*(m+d*signal z) = m*w z + d*(w z*signal z) by intro; ring]
  rw [integral_add (iw.const_mul _) (wi.const_mul _),integral_const_mul,integral_const_mul]
  field_simp

/-- Same oriented shock laws for the two paths, as with independent
centered normal draws. m₁ and m₀ are the original regime means. -/
theorem upward {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c)
    (ix : Integrable id μ) (iv : Integrable id ν)
    (mx : (∫ x, x ∂μ) = 0) (mv : (∫ w, w ∂ν) = 0) (m₁ m₀ : ℝ) :
    m₁-m₀ < cellMean μ ν (-1/2) (3/10) u c m₁ 1 -
      cellMean μ ν (1/2) (1/2) v c m₀ (-1) := by
  obtain ⟨i,hi,e⟩ := move (-1/2) (3/10) hu hc ix iv mx mv m₁ 1
  obtain ⟨j,hj,f⟩ := move (1/2) (1/2) hv hc ix iv mx mv m₀ (-1)
  rw [e,f]
  linarith

end
end CausalEconometrics.IPTW
