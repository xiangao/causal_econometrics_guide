import ProfileInference.LotteryOdds

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def odds (p : ι → ℝ) (i : ι) := p i / (1 - p i)

def pattern (p : ι → ℝ) (A : Finset ι) :=
  (∏ i ∈ A, p i) * ∏ i ∈ Aᶜ, (1-p i)

theorem factorize {p : ι → ℝ} (h : ∀ i, p i < 1) (A : Finset ι) :
    pattern p A = (∏ i, (1-p i)) * ∏ i ∈ A, odds p i := by
  rw [pattern,← prod_mul_prod_compl A (fun i => 1-p i),mul_right_comm,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => (mul_div_cancel₀ _ (sub_pos.mpr (h i)).ne').symm

/-- Condition the independent label model on the right count. A common
multiplier in all odds cancels from the conditional probability. -/
theorem conditional {p w : ι → ℝ} {c : ℝ} (hp : ∀ i, p i < 1)
    (hc : 0 < c) (hw : ∀ i, odds p i = c * w i)
    (S : Finset ι) (n k : ℕ) :
    (∑ A ∈ draws ι n with hits S A ≤ k, pattern p A) /
       (∑ A ∈ draws ι n, pattern p A) =
    low (range (n+1)) k (classWeight w S n) := by
  let t := (∏ i, (1-p i)) * c^n
  have ht : 0 < t := mul_pos (prod_pos fun i _ => sub_pos.mpr (hp i)) (pow_pos hc _)
  have eq (A : Finset ι) (h : A ∈ draws ι n) : pattern p A = t * ∏ i ∈ A, w i := by
    rw [factorize hp]
    simp only [hw,prod_mul_distrib,prod_const,inDraw.mp h,t,mul_assoc]
  have member (A : Finset ι) (h : A ∈ draws ι n) : hits S A ∈ range (n+1) := by
    rw [mem_range,Nat.lt_succ_iff,← inDraw.mp h]
    exact card_le_card inter_subset_left
  have den : (∑ A ∈ draws ι n, pattern p A) = t * ∑ j ∈ range (n+1), classWeight w S n j := by
    unfold classWeight
    rw [sum_fiberwise_of_maps_to member,mul_sum]
    exact sum_congr rfl eq
  have num : (∑ A ∈ draws ι n with hits S A ≤ k, pattern p A) =
      t * ∑ j ∈ range (n+1) with j ≤ k, classWeight w S n j := by
    have sub (A : Finset ι) (h : A ∈ (draws ι n).filter fun a => hits S a ≤ k) :
        hits S A ∈ (range (n+1)).filter fun j => j ≤ k :=
      mem_filter.mpr ⟨member A (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    rw [← sum_fiberwise_of_maps_to sub,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [filter_filter,classWeight,mul_sum]
    refine sum_congr ?_ (fun A h => eq A (mem_filter.mp h).1)
    · exact filter_congr fun A _ => ⟨And.right,fun e => ⟨e.symm ▸ (mem_filter.mp hj).2,e⟩⟩
  rw [num,den,mul_div_mul_left _ _ ht.ne',low]

end
end CausalEconometrics.Lottery
