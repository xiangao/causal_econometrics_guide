import ProfileInference.LotteryBinary

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open Synthetic.Assignment

def imbalance (A : Finset ι) : ℝ := 2*A.card - (Fintype.card ι : ℝ)

def countTail (N n : ℕ) :=
  ∑ j ∈ range (N+1), if |2*(n : ℝ) - N| ≤ |2*(j : ℝ) - N| then N.choose j else 0

omit [DecidableEq ι] in
theorem binomial (a : Finset ι) :
    p imbalance a = (countTail (Fintype.card ι) a.card : ℝ) /
      2^(Fintype.card ι) := by
  rw [p,tail,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,countTail]
  congr 2
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (Fintype.card ι + 1))
    (by intro A _; exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ A)))]
  refine sum_congr rfl fun j _ => ?_
  rw [← total (ι := ι) j,draws,powersetCard_eq_filter,powerset_univ,filter_filter]
  split_ifs with h
  · congr 1
    refine filter_congr fun A _ => ⟨And.right,fun e => ⟨?_,e⟩⟩
    unfold imbalance
    rw [e]; exact h
  · rw [card_eq_zero,filter_eq_empty_iff]
    intro A _ ha
    apply h
    rw [← ha.2]
    exact ha.1

omit [DecidableEq ι] in
theorem balanced (a : Finset ι) (e : 2*a.card = Fintype.card ι) : p imbalance a = 1 := by
  have z : imbalance a = 0 := sub_eq_zero.mpr (by exact_mod_cast e)
  have all : tail imbalance a = univ := by simp [tail,z,abs_nonneg]
  rw [p,all,card_univ,div_self (by positivity)]

/-- A uniformly sampled latent group receives the right label. Each
outcome equals latent membership under *both* labels. -/
def potential (U : Finset ι) (_label : Bool) := binary U

omit [Fintype ι] in
theorem sharpNull (U : Finset ι) : potential U true = potential U false := rfl

theorem selected (U : draws (Fin 8) 4) :
    p imbalance U.val = 1 ∧
    p (fun A : draws (Fin 8) 4 => diff (potential U.val false) A) U = 1/35 := by
  have c := inDraw.mp U.property
  refine ⟨balanced _ (by rw [c]; decide),?_⟩
  unfold potential
  rw [hypergeometric _ (by decide) (by decide),Fintype.card_fin,
    show hits U.val U.val = 4 by simp [hits,c],c]
  norm_num [extreme,ways,score,sum_range_succ,Nat.choose]

end
end CausalEconometrics.Lottery
