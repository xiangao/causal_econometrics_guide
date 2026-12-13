import ProfileInference.CoxMean

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {f g : (J → ℝ) → ℝ}

def gate (D : Design Z J) (f : Z → ℝ) (a : Z) := if D.event a then f a else 0

namespace Regular
variable (h : D.Regular P τ) (m : D.Mark P b f)
include h m

omit m [IsProbabilityMeasure P] in
theorem gateMeas {u : Z → ℝ} (v : Measurable u) : Measurable (D.gate u) :=
  by rw [show D.gate u = {a | D.event a = true}.indicator u by funext a; simp [gate,Set.indicator]]; exact v.indicator h.eventSet

omit m [IsProbabilityMeasure P] in
theorem gateInt {u : Z → ℝ} (v : Integrable u P) : Integrable (D.gate u) P :=
  by rw [show D.gate u = {a | D.event a = true}.indicator u by funext a; simp [gate,Set.indicator]]; exact v.indicator h.eventSet

omit [IsProbabilityMeasure P] in
theorem timesAvg {u : Z → ℝ} (v : Integrable u P) :
    Integrable (fun a => u a * D.avg P b f (D.y a)) P := by
  apply (v.abs.mul_const (D.cap P b f τ)).mono'
    (v.aestronglyMeasurable.mul ((h.avgMeas m).comp h.my).aestronglyMeasurable)
  filter_upwards with a
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.avgBound m (h.time a).2) (abs_nonneg _)

theorem avgInt : Integrable (fun a => D.avg P b f (D.y a)) P := by
  simpa using h.timesAvg m (integrable_const (1:ℝ))

omit [IsProbabilityMeasure P] in
theorem tiltInt (t : ℝ) : Integrable (fun a => D.active b t a * f (D.x a)) P := by
  simpa [active,ite_mul,tiltMark] using h.tailInt m.weighted t

omit m [IsProbabilityMeasure P] in
theorem balanceAt {t : ℝ} (l : t ≤ τ) (u : ℝ → ℝ) :
    D.intensity P b (fun s x => f x*u s) t =
      D.intensity P b (fun s _ => D.avg P b f s*u s) t := by
  have p := (h.lastPos b).trans_le (h.anti b l)
  have q : (∫ a, D.active b t a * f (D.x a) ∂P) = D.survSum P (D.tiltMark b f) t := by
    simp [active,ite_mul,survSum,tiltMark]
  unfold intensity
  simp only [← mul_assoc,integral_mul_const,q]
  change _ = D.risk P b t * (D.survSum P (D.tiltMark b f) t / D.risk P b t) * u t
  rw [mul_div_cancel₀ _ p.ne']

theorem balance {Λ : Measure ℝ} (law : D.Hazard P τ b Λ) (w : D.Mark P b g) :
    (∫ a, D.gate (fun r => f (D.x r)*D.avg P b g (D.y r)) a ∂P) =
    ∫ a, D.gate (fun r => D.avg P b f (D.y r)*D.avg P b g (D.y r)) a ∂P := by
  have i := law.events (fun t x => f x*D.avg P b g t)
    ((m.meas.comp measurable_snd).mul ((h.avgMeas w).comp measurable_fst))
    (h.gateInt (h.timesAvg w m.raw))
  have j := law.events (fun t _ => D.avg P b f t*D.avg P b g t)
    (((h.avgMeas m).comp measurable_fst).mul ((h.avgMeas w).comp measurable_fst))
    (h.gateInt (h.timesAvg w (h.avgInt m)))
  refine i.2.trans (Eq.trans ?_ j.2.symm)
  apply integral_congr_ae
  filter_upwards [law.horizon] with t l
  exact h.balanceAt l _

theorem balanceFirst {Λ : Measure ℝ} (law : D.Hazard P τ b Λ) :
    (∫ a, D.gate (fun r => f (D.x r)) a ∂P) =
    ∫ a, D.gate (fun r => D.avg P b f (D.y r)) a ∂P := by
  have i := law.events (fun _ x => f x)
    (m.meas.comp measurable_snd) (h.gateInt m.raw)
  have j := law.events (fun t _ => D.avg P b f t)
    ((h.avgMeas m).comp measurable_fst) (h.gateInt (h.avgInt m))
  refine i.2.trans (Eq.trans ?_ j.2.symm)
  apply integral_congr_ae
  filter_upwards [law.horizon] with t l
  simpa only [mul_one] using h.balanceAt (b := b) (f := f) l (fun _ => 1)

end Regular
end Design

end
end CausalEconometrics.Cox
