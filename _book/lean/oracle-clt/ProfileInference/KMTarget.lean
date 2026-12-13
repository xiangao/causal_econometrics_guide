import ProfileInference.KMModel
import ProfileInference.IPTWStep

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open GFormula Set

variable {Z : Type} {H : MeasurableSpace Z} [m : MeasurableSpace Z] {P : Measure Z}
  [IsProbabilityMeasure P] {T C : Measure ℝ} {X Y V W : Z → ℝ} {A : Set Z}

/-- Apply the single-decision cancellation argument to every measurable
set of potential event and censoring times. W is the nonnegative version
of the inverse arm weight, zero off the arm. -/
theorem arm (sub : H ≤ m) (action : MeasurableSet A)
    (mx : Measurable X) (my : Measurable Y) (mv : Measurable V)
    (start : ∀ z, 0 ≤ min (X z) (Y z))
    (same : ∀ z ∈ A, X z = V z)
    (joint : P.map (fun z => (V z,Y z)) = T.prod C)
    (assign : ∀ s : Set (ℝ × ℝ), MeasurableSet s →
      exchange P H A (((fun z => (V z,Y z)) ⁻¹' s).indicator (fun _ => (1:ℝ))))
    (pos : ∀ᵐ z ∂P, 0 < propensity P H A z)
    (mw : Measurable W) (iw : Integrable W P) (pw : ∀ z, 0 ≤ W z)
    (weight : W =ᵐ[P] A.indicator (1 / propensity P H A)) :
    Model P T C X Y W := by
  refine ⟨mx,my,mw,iw,pw,start,Measure.ext fun s hs => ?_⟩
  let D := (fun z => (V z,Y z)) ⁻¹' s
  let B := (fun z => (X z,Y z)) ⁻¹' s
  have md : MeasurableSet D := (mv.prodMk my) hs
  have mb : MeasurableSet B := (mx.prodMk my) hs
  let J := D.indicator (fun _ => (1:ℝ))
  have ij : Integrable J P := (integrable_const _).indicator md
  have eq : B.indicator W =ᵐ[P] A.indicator ((1 / propensity P H A)*J) := by
    filter_upwards [weight] with z w
    by_cases a : z ∈ A
    · have e : z ∈ B ↔ z ∈ D := by simp [B,D,same z a]
      by_cases b : z ∈ D <;> simp [w,a,J,e,b]
    simp [w,a]
  have i := (integrable_indicator_iff action).mp ((iw.indicator mb).congr eq)
  have key := IPTW.cancel (W := 1) sub action (assign s hs) pos
    (measurable_const (a := (1:ℝ))) ij (by simpa using ij) i
  rw [one_mul,← integral_indicator action,← integral_congr_ae eq,integral_indicator mb] at key
  rw [← joint,Measure.map_apply (mx.prodMk my) hs,Measure.map_apply (mv.prodMk my) hs,
    withDensity_apply _ mb,← ofReal_integral_eq_lintegral_ofReal iw.integrableOn
      (Eventually.of_forall pw),key]
  rw [integral_indicator_const _ md,smul_eq_mul,mul_one,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end
end CausalEconometrics.KM
