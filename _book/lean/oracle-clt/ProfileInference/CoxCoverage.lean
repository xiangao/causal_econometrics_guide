import ProfileInference.CoxFitted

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
  {Λ : Measure ℝ}

namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data
variable {T : ℕ → Ω → J → ℝ}
  (law : D.Hazard P τ b Λ) (full : D.Full P τ)
  (meas : ∀ n j, Measurable (fun ω => T n ω j))
  (accurate : ∀ᵐ ω ∂μ, Tendsto (fun n =>
    normalized (D.residual U (fun _ _ _ => 0) T) n ω) atTop (𝓝 0))
include law full meas accurate

variable [IsProbabilityMeasure μ] [DecidableEq J]

/-- Inference for the unrounded Cox fit with full risk sets. Sequential centering
and a vanishing bound on normalized increments remain explicit hypotheses.
The two information limits and coefficient consistency are consequences. -/
theorem coxWald (order : D.SequentialLaw μ U (fun _ _ _ => 0) b)
    (rank : (D.information P b).det ≠ 0)
    (j : J) (p : 0 < (D.information P b)⁻¹ j j) (z : ℝ) (hz : 0 ≤ z) :
    let s := D.standardError U (fun _ _ _ => 0) T j
    let v := (D.information P b)⁻¹ j j
    TendstoInDistribution (statistic T b j) atTop id (fun _ => μ)
      (gaussianReal 0 v.toNNReal) ∧
    WaldLimits μ (fun n ω => T n ω j) s (b j) (Real.sqrt v) z ∧
    Tendsto (fun n => μ {ω | exp (b j) ∈ Set.Icc
      (exp (T n ω j - z * s n ω)) (exp (T n ω j + z * s n ω))})
        atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have fit := h.solution data law full meas accurate
  have a := h.agreement (h.moments b) data law
  have v := h.stable (h.moments b) data
  exact ⟨fit.normal order a v rank (D.symmetric P b) j,
    fit.interval order a v rank (D.symmetric P b) j p z hz⟩

end Regular
end Design

end
end CausalEconometrics.Cox
