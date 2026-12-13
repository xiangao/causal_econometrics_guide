import ProfileInference.MediationDraw

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]

/-- Within a baseline stratum, q is the law of Z under a and t the
marginal law of M under c. Break their within-person dependence. -/
def mix (q : Z → ℝ) (t : M → ℝ) (b : Z → M → ℝ) :=
  ∑ z, ∑ i, q z * t i * b z i

def u (t : M → ℝ) (b : Z → M → ℝ) (z : Z) := ∑ i, t i * b z i
def pseudo (q : Z → ℝ) (b : Z → M → ℝ) (i : M) := ∑ z, q z * b z i

theorem byZ (q : Z → ℝ) (t : M → ℝ) (b : Z → M → ℝ) :
    mix q t b = ∑ z, q z * u t b z := by
  simp only [mix,u,mul_sum,mul_assoc]

theorem byM (q : Z → ℝ) (t : M → ℝ) (b : Z → M → ℝ) :
    mix q t b = ∑ i, t i * pseudo q b i := by
  rw [mix,sum_comm]
  simp only [pseudo,mul_sum,mul_assoc,mul_left_comm]

/-- The reverse regressions in cv_eif reconstruct the weight for
transporting the joint (Z,M) under a to the product q × t. -/
theorem reverseRatio {ga gc ha hc q r j t pa p : ℝ}
    (ah : ha * p = ga * pa) (ch : hc * p = gc * t) (zr : r * pa = j)
    (ans : ha ≠ 0) (cns : gc ≠ 0) (rns : r ≠ 0) :
    j * (ga/gc * (q/r) * (hc/ha)) = q * t := by
  rw [← zr]
  field_simp
  linear_combination q * hc * (-ah) + q * ha * ch

/-- Each outcome correction has unit expected weight within a stratum. -/
theorem normalized (q : Z → ℝ) (t : M → ℝ) (j w : Z → M → ℝ)
    (a : ∑ z, q z = 1) (c : ∑ i, t i = 1)
    (e : ∀ z i, j z i * w z i = q z * t i) :
    ∑ z, ∑ i, j z i * w z i = 1 := by
  simp only [e,← mul_sum,c,mul_one,a]

/-- The Z correction for a binary confounder as used in cv_eif. -/
theorem binaryZ (q x f₁ f₀ : ℝ) :
    (x*f₁+(1-x)*f₀) - (q*f₁+(1-q)*f₀) = (f₁-f₀)*(x-q) := by ring

end Intervention

end
end CausalEconometrics.Mediation
