import ProfileInference.MediationTargeted

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]

/-- If treatment and Z are fitted correctly, their two score terms
eliminate k and v. The normalized weight w may still be wrong. -/
theorem populationBias (q : Z → ℝ) (t : M → ℝ) (j b f w : Z → M → ℝ)
    (k : Z → ℝ) (v : ℝ) :
    corrected q q t j b f w k v 1 1 - mix q t b =
      ∑ z, ∑ i, (j z i*w z i-q z*t i)*(b z i-f z i) := by
  rw [remainder]
  simp

/-- In the direct contrast, both mediator terms use the control arm.
With A binary, only the control Z term can have a nonzero product
with their difference. a, c are the two inverse arm probabilities. -/
theorem sharedControl {x : ℝ} (binary : x=0 ∨ x=1) (a c z₁ z₀ m₁ m₀ : ℝ) :
    (x*a*z₁ - (1-x)*c*z₀) * ((1-x)*c*m₁ - (1-x)*c*m₀) =
      -(1-x)*c^2*z₀*(m₁-m₀) := by
  rcases binary with h|h <;> rw [h] <;> ring

/-- If the first Z is 1, the raw regressions used to form offsets
enter opposite tilts. This is the resulting change in the pseudo-outcome. -/
theorem swappedUpdate (q b₀ b₁ : ℝ) (f₀ f₁ : ℝ → ℝ) :
    (q*f₁ b₀+(1-q)*f₀ b₁) - (q*f₁ b₁+(1-q)*f₀ b₀) =
      (1-q)*(f₀ b₁-f₀ b₀)-q*(f₁ b₁-f₁ b₀) := by ring

/-- A finite logistic regression cannot represent the response
probability in the zero-denominator cells of the chapter generator. -/
theorem deterministic (s : ℝ) : 1/(1+exp (-s)) < 1 := by
  exact (div_lt_one (by positivity : 0 < 1+exp (-s))).mpr (lt_add_of_pos_right _ (exp_pos _))

end Intervention

end
end CausalEconometrics.Mediation
