import ProfileInference.BARTTree
import ProfileInference.BARTMetropolis

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

/-- One forest component with the remaining trees and noise scale
held fixed. Leaf index types may vary with the structure. -/
structure Block (I S : Type) [Fintype I] where
  data : Data I
  labels : S → Type
  finite : ∀ s, Fintype (labels s)
  dec : ∀ s, DecidableEq (labels s)
  route : ∀ s, I → labels s
  support : ∀ s, Data.valid (route s)
  mass : S → ℝ
  positive : ∀ s, 0 < mass s

attribute [instance] Block.finite Block.dec

namespace Block
variable {I S : Type} [Fintype I] (B : Block I S)

abbrev leaves (s : S) := B.data.leaf (B.route s)
abbrev Test := ∀ s, (B.labels s → ℝ) → ℝ

def weight (s : S) := B.mass s * evidence (B.leaves s)

theorem positiveWeight (s : S) : 0 < B.weight s :=
  mul_pos (B.positive _) (evidencePos _)

def joint (s : S) (f : B.Test) :=
  B.mass s * ∫ x, B.data.kernel (x ∘ B.route s) * f s x ∂prior (B.leaves s)

theorem disintegrate (s : S) (f : B.Test) :
    B.joint s f = B.data.kernel 0 * (B.weight s * ∫ x, f s x ∂posterior (B.leaves s)) := by
  have h (x) : B.data.kernel (x ∘ B.route s) * f s x =
      B.data.kernel 0 * (likelihood (B.leaves s) x * f s x) := by
    rw [leaves,Data.treeLikelihood,← mul_assoc,mul_div_cancel₀ _ (B.data.kernelPos 0).ne']
  unfold joint
  simp_rw [h]
  rw [integral_const_mul,bayesIntegral,weight]
  ring

variable [Fintype S] [Nonempty S]

def total := ∑ s, B.joint s (fun _ _ => 1)
def expectation (f : B.Test) := (∑ s, B.joint s f) / B.total

omit [Nonempty S] in
theorem normalizer : B.total = B.data.kernel 0 * ∑ s, B.weight s := by
  simp only [total,disintegrate,integral_const,probReal_univ,one_smul,mul_one,Finset.mul_sum]

theorem totalPos : 0 < B.total := by
  rw [normalizer]
  exact mul_pos (B.data.kernelPos _) (Finset.sum_pos (fun s _ => B.positiveWeight s)
    Finset.univ_nonempty)

theorem normalized : B.expectation (fun _ _ => 1) = 1 := div_self B.totalPos.ne'

omit [Nonempty S] in
theorem jointMean (f : B.Test) :
    B.expectation f =
      (∑ s, B.weight s * ∫ x, f s x ∂posterior (B.leaves s)) / ∑ s, B.weight s := by
  unfold expectation
  simp_rw [B.disintegrate]
  rw [← Finset.mul_sum,B.normalizer,mul_div_mul_left _ _ (B.data.kernelPos 0).ne']

variable [DecidableEq S] (Q : Proposal S)

/-- Resample all leaves after either accepting or rejecting a proposal. -/
def next (f : B.Test) : B.Test := fun s _ =>
  ∑ t, Q.step B.weight s t * ∫ z, f t (update (B.leaves t) z) ∂draws (B.labels t)

omit [Nonempty S] in
/-- At fixed partial residuals the collapsed structure step followed by
Gaussian draws preserves the joint conditional posterior for every
bounded measurable test. The identity also holds for unbounded tests
under the library's total integral convention. -/
theorem blockInvariant (f : B.Test) (m : ∀ s, Measurable (f s)) :
    B.expectation (B.next Q f) = B.expectation f := by
  have h (s : S) :
      (∫ z, f s (update (B.leaves s) z) ∂draws (B.labels s)) =
        ∫ x, f s x ∂posterior (B.leaves s) := by
    have law := sampleLeaves (B.leaves s)
    rw [← law.map_eq,integral_map law.measurable.aemeasurable (m s).aestronglyMeasurable]
  rw [jointMean,jointMean]
  simp only [next,integral_const,probReal_univ,one_smul,h]
  rw [Q.invariant _ B.positiveWeight (fun s => ∫ x, f s x ∂posterior (B.leaves s))]

end Block

end
end CausalEconometrics.BART
