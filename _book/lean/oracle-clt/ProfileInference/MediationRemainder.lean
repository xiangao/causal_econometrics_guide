import ProfileInference.MediationTransport

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]

variable (q t₀ : Z → ℝ) (t : M → ℝ) (j b f w : Z → M → ℝ)
  (k : Z → ℝ) (v ra rc : ℝ)

/-- Conditional mean of the uncentered one-step row. t₀ is the working
Z law. f, w, k and v are the working response, transport weight, Z
regression and final baseline regression. The two ratios are true arm
probability divided by fitted probability. -/
def corrected (q t₀ : Z → ℝ) (t : M → ℝ) (j b f w : Z → M → ℝ)
    (k : Z → ℝ) (v ra rc : ℝ) :=
  v + (∑ z, ∑ i, ra*j z i*w z i*(b z i-f z i)) +
    ra * (∑ z, (q z-t₀ z)*k z) + rc * (mix t₀ t f - v)

/-- Exact bias, allowing the auxiliary regressions to be fitted separately.
The three lines correspond to the Y, Z and M residuals. -/
theorem remainder :
    corrected q t₀ t j b f w k v ra rc - mix q t b =
      (∑ z, ∑ i, (ra*j z i*w z i-q z*t i)*(b z i-f z i)) +
      (∑ z, (q z-t₀ z)*(ra*k z-u t f z)) +
      (rc-1)*(mix t₀ t f-v) := by
  have y : (∑ z, ∑ i, (ra*j z i*w z i-q z*t i)*(b z i-f z i)) =
      (∑ z, ∑ i, ra*j z i*w z i*(b z i-f z i)) - (mix q t b - mix q t f) := by
    unfold mix
    simp only [← sum_sub_distrib]
    apply sum_congr rfl; intro z _
    apply sum_congr rfl; intro i _
    ring
  have a : (∑ z, (q z-t₀ z)*(ra*k z-u t f z)) =
      ra * (∑ z, (q z-t₀ z)*k z) - (mix q t f - mix t₀ t f) := by
    rw [byZ,byZ,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro z _
    ring
  rw [corrected,y,a]
  ring

theorem unbiased
    (out : ∀ z i, ra*j z i*w z i = q z*t i ∨ b z i = f z i)
    (hist : ∀ z, q z = t₀ z ∨ ra*k z = u t f z)
    (src : rc = 1 ∨ v = mix t₀ t f) :
    corrected q t₀ t j b f w k v ra rc = mix q t b := by
  apply sub_eq_zero.mp
  rw [remainder]
  have y (z : Z) (i : M) :
      (ra*j z i*w z i-q z*t i)*(b z i-f z i) = 0 := by
    rcases out z i with h|h <;> simp [h]
  have a (z : Z) : (q z-t₀ z)*(ra*k z-u t f z) = 0 := by
    rcases hist z with h|h <;> simp [h]
  rcases src with h|h <;> simp [y,a,h]

end Intervention

end
end CausalEconometrics.Mediation
