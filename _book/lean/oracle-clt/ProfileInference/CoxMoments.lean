import ProfileInference.CoxBalance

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

def firstMoment (D : Design Z J) (P : Measure Z) (b : J → ℝ) (f : (J → ℝ) → ℝ) :=
  ∫ a, D.gate (fun r => D.avg P b f (D.y r)) a ∂P

def pairMoment (D : Design Z J) (P : Measure Z) (b : J → ℝ) (f g : (J → ℝ) → ℝ) :=
  ∫ a, D.gate (fun r => D.avg P b f (D.y r)*D.avg P b g (D.y r)) a ∂P

namespace Regular
variable (h : D.Regular P τ) (m : D.Mark P b f)
include h m
variable (data : Sample μ P U) (one : D.Mark P b (fun _ => 1))
include data one

theorem firstLimit :
    ∀ᵐ ω ∂μ, ∀ c : ℕ → J → ℝ, Tendsto c atTop (𝓝 b) →
      Tendsto (fun n => scoreMean n (fun i => if D.event (U i ω) then
        D.sampleAvg (fun j => U j ω) (c n) f n i else 0)) atTop (𝓝 (D.firstMoment P b f)) := by
  have s := BLP.Model.strong data (h.gateMeas ((h.avgMeas m).comp h.my)) (h.gateInt (h.avgInt m))
  filter_upwards [h.means m one data,s] with ω a l
  exact fun c t => ((a c t).gate (fun i => D.event (U i ω))).average l

theorem pairLimit (w : D.Mark P b g) :
    ∀ᵐ ω ∂μ, ∀ c : ℕ → J → ℝ, Tendsto c atTop (𝓝 b) →
      Tendsto (fun n => scoreMean n (fun i => if D.event (U i ω) then
        D.sampleAvg (fun j => U j ω) (c n) f n i *
        D.sampleAvg (fun j => U j ω) (c n) g n i else 0)) atTop (𝓝 (D.pairMoment P b f g)) := by
  have s := BLP.Model.strong data
    (h.gateMeas (((h.avgMeas m).comp h.my).mul ((h.avgMeas w).comp h.my)))
    (h.gateInt (h.timesAvg w (h.avgInt m)))
  filter_upwards [h.means m one data,h.means w one data,s] with ω a v l
  intro c t
  have k := (a c t).mul (v c t) (fun i => h.avgBound m (h.time (U i ω)).2)
    (fun i => h.avgBound w (h.time (U i ω)).2)
  exact (k.gate (fun i => D.event (U i ω))).average l

variable {Λ : Measure ℝ} (law : D.Hazard P τ b Λ)
include law

omit one in
theorem rawLimit :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scoreMean n (fun i =>
      D.gate (f ∘ D.x) (U i ω))) atTop (𝓝 (D.firstMoment P b f)) := by
  rw [firstMoment,← h.balanceFirst m law]
  exact BLP.Model.strong data (h.gateMeas (m.meas.comp (Measurable.of_eval h.mx))) (h.gateInt m.raw)

theorem mixedLimit (w : D.Mark P b g) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => scoreMean n (fun i =>
      f (D.x (U i ω)) * (if D.event (U i ω) then
      D.sampleAvg (fun j => U j ω) b g n i else 0))) atTop (𝓝 (D.pairMoment P b f g)) := by
  have mf : Measurable (f ∘ D.x) := m.meas.comp (Measurable.of_eval h.mx)
  have ma : Measurable (fun a => |f (D.x a)|) := by simpa [Function.comp] using mf.norm
  have a := BLP.Model.strong data ma m.raw.abs
  have v := BLP.Model.strong data (h.gateMeas (mf.mul ((h.avgMeas w).comp h.my)))
    (h.gateInt (h.timesAvg w m.raw))
  filter_upwards [h.means w one data,a,v] with ω s t l
  rw [pairMoment,← h.balance m law w]
  apply ((s (fun _ => b) tendsto_const_nhds).gate
    (fun i => D.event (U i ω))).weighted _ t
  simpa only [gate,Pi.mul_apply,Function.comp_apply,mul_ite,mul_zero] using l

end Regular
end Design

end
end CausalEconometrics.Cox
