import ProfileInference.BARTStructure
import ProfileInference.BARTBackfit
import ProfileInference.BARTContrast

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {I S : Type} [Fintype I]

/-- The offset cancels, and each component contributes a signed
difference of the two routing frequencies times its leaf parameter. -/
theorem forestEffect (m : ℕ) (J : ℕ → Type) [∀ j, Fintype (J j)]
    [∀ j, DecidableEq (J j)] (x : ∀ j, J j → ℝ)
    (a b : ∀ j, I → J j) (offset : ℝ) :
    (∑ i, ((offset + ∑ j ∈ Finset.range m, x j (a j i)) -
      (offset + ∑ j ∈ Finset.range m, x j (b j i)))) / Fintype.card I =
    ∑ j ∈ Finset.range m, ∑ k, balance (a j) (b j) k * x j k := by
  simp only [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [← contrastWeights,effect,average,average,Finset.sum_sub_distrib,sub_div]

namespace Block
variable (B : Block I S)

def package (s : S) (z : B.labels s → ℝ) (j : B.labels s) :=
  let L := B.leaves s j
  L.b * (L.M / L.b) / (1/L.v + L.b) + z j / Real.sqrt (1/L.v + L.b)

theorem sameUpdate (s : S) : B.package s = update (B.leaves s) := by
  funext z j
  exact B.data.packageDraw (B.route s) (B.support s) j (z j)

theorem updateLaw (s : S) :
    MeasurePreserving (B.package s) (draws (B.labels s)) (posterior (B.leaves s)) := by
  rw [B.sameUpdate]
  exact sampleLeaves _

variable [Fintype S] [DecidableEq S]
  (M : S → Menu) (dest : ∀ s, (M s).Action → Option S)

theorem packageInvariant (f : B.Test) (m : ∀ s, Measurable (f s)) :
    B.expectation (fun s _ => ∑ t,
      (sampler M dest).step B.weight s t *
        ∫ z, f t (B.package t z) ∂draws (B.labels t)) = B.expectation f := by
  simp_rw [B.sameUpdate]
  exact treeUpdateInvariant M dest B f m

end Block

end
end CausalEconometrics.BART
