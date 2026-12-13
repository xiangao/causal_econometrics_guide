import ProfileInference.MediationInfluence
import ProfileInference.LMTPInterval

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention
open CausalEconometrics.Influence

/-- Impact of exchanging the response predictions for Z=0 and Z=1.
The weighted average uses the probability of Z=1. -/
theorem swapped (q b₀ b₁ : ℝ) :
    (q*b₀ + (1-q)*b₁) - (q*b₁ + (1-q)*b₀) = (1-2*q)*(b₁-b₀) := by ring

theorem unchanged (q b₀ b₁ : ℝ) :
    (q*b₀ + (1-q)*b₁) = (q*b₁ + (1-q)*b₀) ↔ q = 1/2 ∨ b₁=b₀ := by
  rw [← sub_eq_zero,swapped,mul_eq_zero,sub_eq_zero (a := b₁)]
  constructor
  · rintro (h|h)
    · left; linarith
    · exact Or.inr h
  · rintro (h|h)
    · left; linarith
    · exact Or.inr h

def reported (f g : ℕ → ℝ) (a b : ℝ) (i : ℕ) := (f i-a)-(g i-b)

theorem reportMean {n : ℕ} (hn : n ≠ 0) (f g : ℕ → ℝ) (a b : ℝ) :
    scoreMean n (reported f g a b) =
      scoreMean n f - scoreMean n g - (a-b) := by
  simp only [scoreMean,reported,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem reportSE (n : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    scoreSE n (reported f g a b) = scoreSE n (fun i => f i-g i) := by
  have e : reported f g a b = fun i => (f i-g i)-(a-b) := by
    funext i; unfold reported; ring
  rw [e,LMTP.shiftSE]

/-- Difference between the final augmented estimate and the plug-in
is the sum of the three *final* scores. -/
theorem finalScore (n : ℕ) (v y z m : ℕ → ℝ) :
    scoreMean n (fun i => v i+y i+z i+m i) - scoreMean n v =
      scoreMean n y + scoreMean n z + scoreMean n m := by
  simp only [scoreMean,sum_add_distrib]
  ring

/-- Fold normalization has a product remainder if the empirical weight
mean is close to one and the unnormalized correction is small. -/
theorem normalizeFold (n : ℕ) (f w : ℕ → ℝ) :
    scoreMean n (fun i => f i/scoreMean n w) - scoreMean n f =
      ((scoreMean n w)⁻¹-1)*scoreMean n f := by
  unfold scoreMean
  rw [← sum_div]
  ring

end Intervention

end
end CausalEconometrics.Mediation
