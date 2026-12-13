import ProfileInference.BARTLeaf

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

variable {S : Type} [Fintype S]

/-- Finite admissible structures. Proposal mass spent on inadmissible
splits can be omitted since it contributes only to staying put. -/
structure Proposal (S : Type) [Fintype S] where
  q : S → S → ℝ
  nonneg : ∀ i j, 0 ≤ q i j
  budget : ∀ i, ∑ j, q i j ≤ 1

namespace Proposal
variable (Q : Proposal S) (w : S → ℝ)

def move (i j : S) := min (w i * Q.q i j) (w j * Q.q j i) / w i
def stay (i : S) := 1 - ∑ j, Q.move w i j

theorem moveRange (p : ∀ i, 0 < w i) (i j : S) :
    Q.move w i j ∈ Set.Icc 0 (Q.q i j) := by
  have h (x y) := mul_nonneg (p x).le (Q.nonneg x y)
  refine ⟨div_nonneg (le_min (h i j) (h j i)) (p i).le,?_⟩
  rw [move,div_le_iff₀ (p i),mul_comm (Q.q i j)]
  exact min_le_left _ _

theorem stayNonneg (p : ∀ i, 0 < w i) (i : S) : 0 ≤ Q.stay w i :=
  sub_nonneg.mpr ((Finset.sum_le_sum fun j _ => (Q.moveRange w p i j).2).trans (Q.budget i))

theorem ratio (p : ∀ i, 0 < w i) {i j : S} (h : 0 < Q.q i j) :
    Q.move w i j = Q.q i j * min 1 (w j*Q.q j i/(w i*Q.q i j)) := by
  rw [move,mul_min_of_nonneg _ _ h.le,mul_one,div_eq_mul_inv,
    min_mul_of_nonneg _ _ (inv_nonneg.mpr (p i).le)]
  congr 1 <;> field_simp [(p i).ne']

theorem logTest {x u : ℝ} (hu : 0 < u) :
    Real.log u < min 0 x ↔ u < min 1 (Real.exp x) := by
  rw [lt_min_iff,lt_min_iff,Real.log_lt_iff_lt_exp hu,Real.log_lt_iff_lt_exp hu,Real.exp_zero]

variable [DecidableEq S]
def step (i j : S) := Q.move w i j + if i = j then Q.stay w i else 0

theorem stepNonneg (p : ∀ i, 0 < w i) (i j : S) : 0 ≤ Q.step w i j := by
  apply add_nonneg (Q.moveRange w p i j).1
  split
  · exact Q.stayNonneg w p i
  exact le_rfl

theorem rowSum (i : S) : ∑ j, Q.step w i j = 1 := by
  simp [step,Finset.sum_add_distrib,stay]

theorem detailedBalance (p : ∀ i, 0 < w i) (i j : S) :
    w i * Q.step w i j = w j * Q.step w j i := by
  by_cases e : i = j
  · rw [e]
  simp [step,e,Ne.symm e,move,
    mul_div_cancel₀ _ (p i).ne',mul_div_cancel₀ _ (p j).ne',min_comm]

theorem stationary (p : ∀ i, 0 < w i) (j : S) :
    ∑ i, w i * Q.step w i j = w j := by
  calc
    _ = ∑ i, w j * Q.step w j i := Finset.sum_congr rfl fun i _ => Q.detailedBalance w p i j
    _ = _ := by rw [← Finset.mul_sum,Q.rowSum,mul_one]

theorem invariant (p : ∀ i, 0 < w i) (f : S → ℝ) :
    ∑ i, w i * (∑ j, Q.step w i j * f j) = ∑ j, w j * f j := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul,Q.stationary w p]

end Proposal

end
end CausalEconometrics.BART
