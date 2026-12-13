import ProfileInference.LotteryMonteCarlo

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

open Synthetic.Assignment
variable {A : Type} [Fintype A] [Nonempty A]

/-- Conditional on the observed assignment, independent uniform draws
form a uniform tuple. The raw fraction is zero iff every draw misses. -/
theorem misses (s : A → ℝ) (a : A) (B : ℕ) :
    (Fintype.card {u : Fin B → A // ∀ i, ¬ |s a| ≤ |s (u i)|} : ℝ) /
      Fintype.card (Fin B → A) = (1-p s a)^B := by
  have e := Fintype.card_congr (Equiv.subtypePiEquivPi
    (β := fun _ : Fin B => A) (p := fun _ x => ¬ |s a| ≤ |s x|))
  rw [e,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_subtype_compl (fun x => |s a| ≤ |s x|),Fintype.card_subtype]
  have h : (tail s a).card ≤ Fintype.card A := card_le_univ _
  unfold p
  unfold tail at h ⊢
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h,← div_pow,sub_div,div_self (by positivity)]

/-- With a fixed observation, a smaller absolute score gives
a positive probability of reporting zero even under the null. -/
theorem uncorrected (s : A → ℝ) (a b : A) (lt : |s b| < |s a|) (B : ℕ) :
    0 < (1-p s a)^B := by
  have sub : tail s a ⊂ univ := ssubset_iff_of_subset (subset_univ _)
    |>.mpr ⟨b,mem_univ _,fun h => (not_le.mpr lt) (mem_filter.mp h).2⟩
  have c := card_lt_card sub
  rw [card_univ] at c
  apply pow_pos
  rw [sub_pos,p,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast c

end
end CausalEconometrics.Lottery
