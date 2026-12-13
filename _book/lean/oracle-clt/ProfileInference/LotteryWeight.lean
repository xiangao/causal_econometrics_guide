import ProfileInference.LotteryExtension

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def classWeight (w : ι → ℝ) (S : Finset ι) (n k : ℕ) :=
  ∑ A ∈ draws ι n with hits S A = k, ∏ i ∈ A, w i

/-- Conditional on group size, the assignment weight is the product of
the individual odds in the right group. Split that product at the outcome. -/
theorem productClass (w : ι → ℝ) (S : Finset ι) {n k : ℕ} (hk : k ≤ n) :
    classWeight w S n k = elem w S k * elem w Sᶜ (n-k) := by
  have eq : elem w S k * elem w Sᶜ (n-k) =
      ∑ p ∈ powersetCard k S ×ˢ powersetCard (n-k) Sᶜ,
        (∏ i ∈ p.1, w i) * ∏ i ∈ p.2, w i := by
    rw [sum_product,elem,elem,sum_mul]
    simp_rw [mul_sum]
  rw [eq,classWeight,splitSum S hk]
  refine sum_congr rfl fun p h => ?_
  obtain ⟨u,v⟩ := mem_product.mp h
  exact prod_union (join S p.1 p.2 (mem_powersetCard.mp u).1 (mem_powersetCard.mp v).1).2.2

omit [Fintype ι] [DecidableEq ι] in
theorem reconstruct (w : ι → ℝ) (S : Finset ι) (k : ℕ) :
    (S.card.choose k : ℝ) * avg w S k = elem w S k := by
  by_cases h : k ≤ S.card
  · exact mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos h).ne')
  have z := Nat.choose_eq_zero_of_lt (lt_of_not_ge h)
  have e : powersetCard k S = ∅ := card_eq_zero.mp ((card_powersetCard k S).trans z)
  simp [elem,e,z]

/-- Extend the per-assignment means past the last feasible success
count by a constant. The corresponding classes have weight zero. -/
def pairMean (w : ι → ℝ) (S : Finset ι) (n j : ℕ) :=
  avg w S (min j S.card) * avg w Sᶜ (n-min j S.card)

theorem weightedClass (w : ι → ℝ) (S : Finset ι) {n j : ℕ} (hj : j ≤ n) :
    weighted (Fintype.card ι) S.card n (pairMean w S n) j = classWeight w S n j := by
  rw [weighted,ways,Nat.cast_mul,← card_compl,productClass w S hj]
  by_cases h : j ≤ S.card
  · rw [pairMean,min_eq_left h,mul_mul_mul_comm,reconstruct,reconstruct]
  · rw [← reconstruct w S j,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
    simp

end
end CausalEconometrics.Lottery
