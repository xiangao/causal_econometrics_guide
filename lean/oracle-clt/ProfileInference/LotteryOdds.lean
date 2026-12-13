import ProfileInference.LotteryWeight

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : ℝ} {w : ι → ℝ}
theorem fromOdds (S : Finset ι) (n : ℕ) (g : 1 ≤ G) (bw : ∀ i, 1 ≤ w i ∧ w i ≤ G) :
    Bounded n G (pairMean w S n) := by
  have pos (i : ι) : 0 ≤ w i := zero_le_one.trans (bw i).1
  have nn (j : ℕ) : 0 ≤ pairMean w S n j := mul_nonneg (avgNonneg pos) (avgNonneg pos)
  refine ⟨nn,fun j jn => ?_⟩
  by_cases h : j < S.card
  · rw [pairMean,pairMean,min_eq_left h.le,min_eq_left h]
    by_cases f : n-j ≤ Sᶜ.card
    · have left := (step h bw).1
      have right := (step (show n-(j+1) < Sᶜ.card by omega) bw).2
      rw [show n-(j+1)+1 = n-j by omega] at right
      rw [mul_left_comm G]
      exact mul_le_mul left right (avgNonneg pos) (avgNonneg pos)
    · have z := Nat.choose_eq_zero_of_lt (lt_of_not_ge f)
      have a : avg w Sᶜ (n-j) = 0 := by rw [avg,z,Nat.cast_zero,div_zero]
      rw [a,mul_zero]
      exact mul_nonneg (zero_le_one.trans g) (mul_nonneg (avgNonneg pos) (avgNonneg pos))
  · have eq : pairMean w S n j = pairMean w S n (j+1) := by
      rw [pairMean,pairMean,min_eq_right (le_of_not_gt h),min_eq_right (by omega)]
    rw [eq]
    exact le_mul_of_one_le_left (nn _) g

theorem lowerBoundedOdds (S : Finset ι) (n k : ℕ) (g : 1 ≤ G)
    (bw : ∀ i, 1 ≤ w i ∧ w i ≤ G)
    (den : 0 < ∑ j ∈ range (n+1), classWeight w S n j)
    (ref : 0 < ∑ j ∈ range (n+1), weighted (Fintype.card ι) S.card n (tilt n G) j) :
    low (range (n+1)) k (classWeight w S n) ≤
    low (range (n+1)) k (weighted (Fintype.card ι) S.card n (tilt n G)) := by
  let f := weighted (Fintype.card ι) S.card n (pairMean w S n)
  have eq : ∑ j ∈ range (n+1), f j = ∑ j ∈ range (n+1), classWeight w S n j :=
    sum_congr rfl fun j hj => weightedClass w S (Nat.le_of_lt_succ (mem_range.mp hj))
  refine le_trans (le_of_eq ?_) (worst _ _ k (fromOdds S n g bw)
    (lt_of_lt_of_le zero_lt_one g) (eq.symm ▸ den) ref)
  rw [low,low,← eq]
  congr 1
  exact sum_congr rfl fun j hj => (weightedClass w S
    (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))).symm

def adverse (S : Finset ι) (G : ℝ) (i : ι) := if i ∈ S then 1 else G

omit [Fintype ι] in
theorem admissible (S : Finset ι) (g : 1 ≤ G) (i : ι) :
    1 ≤ adverse S G i ∧ adverse S G i ≤ G := by
  unfold adverse
  split <;> simp [g]

theorem attains (S : Finset ι) {n j : ℕ} (hj : j ≤ n) :
    classWeight (adverse S G) S n j =
    weighted (Fintype.card ι) S.card n (tilt n G) j := by
  have a : elem (adverse S G) S j = (S.card.choose j : ℝ) := by
    rw [elem]
    calc
      _ = ∑ _A ∈ powersetCard j S, (1 : ℝ) := by
        refine sum_congr rfl fun A h => prod_eq_one fun i hi => ?_
        exact ite_eq_left ((mem_powersetCard.mp h).1 hi)
      _ = _ := by simp [card_powersetCard]
  have b : elem (adverse S G) Sᶜ (n-j) = (Sᶜ.card.choose (n-j) : ℝ) * G^(n-j) := by
    rw [elem]
    calc
      _ = ∑ _A ∈ powersetCard (n-j) Sᶜ, G^(n-j) := by
        refine sum_congr rfl fun A h => ?_
        obtain ⟨sub,c⟩ := mem_powersetCard.mp h
        rw [← c,← prod_const]
        exact prod_congr rfl fun i hi => ite_eq_right (mem_compl.mp (sub hi))
      _ = _ := by simp [card_powersetCard,nsmul_eq_mul]
  rw [productClass _ _ hj,a,b,weighted,ways,tilt,card_compl,Nat.cast_mul,mul_assoc]

end
end CausalEconometrics.Lottery
