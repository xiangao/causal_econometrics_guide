import ProfileInference.CoxCoordinates

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

namespace Regular
variable (h : D.Regular P τ)
include h

/-- Global strong consistency. The solver needs only a vanishing
sum of absolute score components per subject. Fractions may depend on
the entire sample. No bounded parameter search region is assumed. -/
theorem consistent {b : J → ℝ} {Λ : Measure ℝ} (law : D.Hazard P τ b Λ)
    (rank : D.Full P τ) (data : Sample μ P U) (r : ℕ → Ω → ℕ → ℝ)
    (fit : ℕ → Ω → J → ℝ)
    (ok : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, Valid (r n ω) n)
    (small : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      size (D.scores (fun i => U i ω) (r n ω) n (fit n ω))) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fit n ω) atTop (𝓝 b) := by
  have all (k : ℕ) := h.sphere law rank data
    (η := fun n ω => size (D.scores (fun i => U i ω) (r n ω) n (fit n ω))) small
    (by positivity : (0:ℝ) < 1/((k:ℝ)+1))
  filter_upwards [ok,ae_all_iff.mpr all] with ω v g
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt e
  filter_upwards [v,g k] with n a l
  exact (D.exclude _ a b (fit n ω) (by positivity) (l _ a) (D.criterion _ _ _ _ _)).trans hk

omit h [IsProbabilityMeasure P] [Fintype J] in
theorem ratioLimit {b : J → ℝ} {fit : ℕ → Ω → J → ℝ}
    (lim : ∀ᵐ ω ∂μ, Tendsto (fun n => fit n ω) atTop (𝓝 b)) (j : J) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => exp (fit n ω j)) atTop (𝓝 (exp (b j))) := by
  filter_upwards [lim] with ω l
  exact (tendsto_pi_nhds.mp l j).rexp

end Regular
end Design

end
end CausalEconometrics.Cox
