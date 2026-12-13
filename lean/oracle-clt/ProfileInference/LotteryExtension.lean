import ProfileInference.LotterySensitivity

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [DecidableEq ι]

def elem (w : ι → ℝ) (S : Finset ι) (k : ℕ) : ℝ :=
  ∑ A ∈ powersetCard k S, ∏ i ∈ A, w i

def avg (w : ι → ℝ) (S : Finset ι) (k : ℕ) := elem w S k / S.card.choose k

/-- Count extensions of a subset by one new member in both directions. -/
theorem extensions (S : Finset ι) (k : ℕ) (f : Finset ι → ι → ℝ) :
    ∑ A ∈ powersetCard k S, ∑ i ∈ S \ A, f A i =
    ∑ B ∈ powersetCard (k+1) S, ∑ i ∈ B, f (B.erase i) i := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.2 p.1,p.2⟩) (fun p _ => ⟨p.1.erase p.2,p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,i⟩ h
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h.2.1 h.1.1,
      by rw [card_insert_of_notMem h.2.2,h.1.2]⟩,mem_insert_self _ _⟩
  · rintro ⟨B,i⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset i B).trans h.1.1,
      by rw [card_erase_of_mem h.2,h.1.2,Nat.add_sub_cancel]⟩,
      mem_sdiff.mpr ⟨h.1.1 h.2,notMem_erase _ _⟩⟩
  · rintro ⟨A,i⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [h.2.2]
  · rintro ⟨B,i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨A,i⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [h.2.2]

variable {w : ι → ℝ} {S : Finset ι} {k : ℕ}

omit [DecidableEq ι] in
theorem avgNonneg (pos : ∀ i, 0 ≤ w i) : 0 ≤ avg w S k :=
  div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun i _ => pos i) (Nat.cast_nonneg _)

theorem countSame (w : ι → ℝ) (S : Finset ι) (k : ℕ) :
    ∑ A ∈ powersetCard k S, ∑ _i ∈ S \ A, ∏ j ∈ A, w j =
    ((S.card-k : ℕ) : ℝ) * elem w S k := by
  rw [elem,mul_sum]
  refine sum_congr rfl fun A h => ?_
  obtain ⟨sub,c⟩ := mem_powersetCard.mp h
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,c]

theorem countAdded (w : ι → ℝ) (S : Finset ι) (k : ℕ) :
    ∑ A ∈ powersetCard k S, ∑ i ∈ S \ A, (∏ j ∈ A, w j) * w i =
    ((k+1 : ℕ) : ℝ) * elem w S (k+1) := by
  rw [extensions S k (fun A i => (∏ j ∈ A, w j)*w i),elem,mul_sum]
  refine sum_congr rfl fun B h => ?_
  calc
    _ = ∑ _i ∈ B, ∏ j ∈ B, w j := sum_congr rfl fun _ hi => prod_erase_mul _ _ hi
    _ = _ := by rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp h).2]

theorem step {G : ℝ} (hk : k < S.card) (bounds : ∀ i, 1 ≤ w i ∧ w i ≤ G) :
    avg w S k ≤ avg w S (k+1) ∧ avg w S (k+1) ≤ G * avg w S k := by
  have pos : 0 < ((S.card-k : ℕ) : ℝ) * S.card.choose k := by
    exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hk) (Nat.choose_pos hk.le)
  have a : ((S.card-k : ℕ) : ℝ) * S.card.choose k * avg w S k =
      ((S.card-k : ℕ) : ℝ) * elem w S k := by
    rw [avg,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hk.le).ne')]
  have b : ((S.card-k : ℕ) : ℝ) * S.card.choose k * avg w S (k+1) =
      ((k+1 : ℕ) : ℝ) * elem w S (k+1) := by
    rw [← Nat.cast_mul,Nat.mul_comm,← Nat.choose_succ_right_eq,Nat.mul_comm,Nat.cast_mul,
      avg,mul_assoc,mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos hk).ne')]
  conv_lhs => rw [← mul_le_mul_iff_right₀ pos]
  conv_rhs => rw [← mul_le_mul_iff_right₀ pos]
  rw [mul_left_comm _ G,a,b,← countSame,← countAdded,mul_sum]
  have nn (A : Finset ι) : 0 ≤ ∏ j ∈ A, w j :=
    prod_nonneg fun j _ => zero_le_one.trans (bounds j).1
  constructor
  · exact sum_le_sum fun A _ => sum_le_sum fun i _ => le_mul_of_one_le_right (nn A) (bounds i).1
  · refine sum_le_sum fun A _ => ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (bounds i).2 (nn A)).trans_eq
      (mul_comm _ _)

end
end CausalEconometrics.Lottery
