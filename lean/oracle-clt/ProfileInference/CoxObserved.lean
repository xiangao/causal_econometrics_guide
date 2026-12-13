import ProfileInference.CoxOrdered
import ProfileInference.CoxHazard

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}
  {T : ℕ → Ω → J → ℝ} [DecidableEq J]

def Coverage (D : Design Z J) (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure Z)
    (U : ℕ → Ω → Z) (b : J → ℝ) (T : ℕ → Ω → J → ℝ) (j : J) (z : ℝ) : Prop :=
    let s := D.standardError U (fun _ _ _ => 0) T j
    let v := (D.information P b)⁻¹ j j
    TendstoInDistribution (statistic T b j) atTop id (fun _ => μ)
      (gaussianReal 0 v.toNNReal) ∧
    WaldLimits μ (fun n ω => T n ω j) s (b j) (Real.sqrt v) z ∧
    Tendsto (fun n => μ {ω | exp (b j) ∈ Set.Icc
      (exp (T n ω j - z * s n ω)) (exp (T n ω j + z * s n ω))})
        atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z)))

namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
  (full : D.Full P τ)
  (meas : ∀ n j, Measurable (fun ω => T n ω j))
  (accurate : ∀ᵐ ω ∂μ, Tendsto (fun n =>
    normalized (D.residual U (fun _ _ _ => 0) T) n ω) atTop (𝓝 0))
  (rank : (D.information P b).det ≠ 0)
include h data full meas accurate rank

/-- Sequential centering and the bound on the largest term follow from
independent sampling and the observed hazard identity. -/
theorem observedWald (law : D.Hazard P τ b Λ)
    (j : J) (p : 0 < (D.information P b)⁻¹ j j) (z : ℝ) (hz : 0 ≤ z) :
    D.Coverage μ P U b T j z :=
  h.coxWald data law full meas accurate (h.sequentialLaw data law) rank j p z hz

theorem densityWald {ν : Measure (J → ℝ)} [SFinite Λ] [SFinite ν]
    {w : ℝ × (J → ℝ) → ℝ} (dens : D.Densities P b Λ ν w)
    (pos : 0 < Λ Set.univ) (horizon : ∀ᵐ t ∂Λ, t ≤ τ)
    (j : J) (p : 0 < (D.information P b)⁻¹ j j) (z : ℝ) (hz : 0 ≤ z) :
    D.Coverage μ P U b T j z :=
  h.observedWald data full meas accurate rank (h.hazardLaw dens pos horizon) j p z hz

end Regular
end Design

end
end CausalEconometrics.Cox
