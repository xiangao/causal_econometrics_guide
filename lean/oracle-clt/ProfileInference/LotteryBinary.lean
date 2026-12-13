import ProfileInference.LotteryCount

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Synthetic.Assignment

def diff (y : ι → ℝ) (A : Finset ι) :=
  (∑ i ∈ A, y i) / A.card - (∑ i ∈ Aᶜ, y i) / Aᶜ.card

def binary (S : Finset ι) (i : ι) : ℝ := if i ∈ S then 1 else 0
def score (N K n k : ℕ) : ℝ := (N : ℝ) * k - (n : ℝ) * K
def extreme (N K n k : ℕ) :=
  ∑ j ∈ range (n+1), if |score N K n k| ≤ |score N K n j| then ways N K n j else 0

omit [Fintype ι] in
theorem success (A S : Finset ι) : (∑ i ∈ A, binary S i) = (hits S A : ℝ) := by
  rw [show hits S A = (A.filter fun i => i ∈ S).card by
    unfold hits; congr 1]
  exact sum_boole _ _

variable {n : ℕ}

theorem contrast (S : Finset ι) (hn : 0 < n) (hn' : n < Fintype.card ι)
    (a : draws ι n) :
    diff (binary S) a = score (Fintype.card ι) S.card n (hits S a) /
      ((n : ℝ) * (Fintype.card ι - (n : ℝ))) := by
  have h := sum_add_sum_compl a.val (binary S)
  rw [success,success,success] at h
  simp only [hits,univ_inter] at h
  have e := eq_sub_of_add_eq' h
  rw [diff,success,success,card_compl,inDraw.mp a.property,Nat.cast_sub hn'.le]
  unfold score hits
  rw [e]
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have d : 0 < (Fintype.card ι : ℝ) - n := sub_pos.mpr (by exact_mod_cast hn')
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem byValue {D : Finset (Finset ι)} (f : Finset ι → Prop) [DecidablePred f] :
    (univ.filter (fun a : D => f a)).card = (D.filter f).card := by
  rw [univ_eq_attach,filter_attach,card_map,card_attach]

theorem hypergeometric (S : Finset ι) (hn : 0 < n) (hn' : n < Fintype.card ι)
    (a : draws ι n) :
    p (fun b : draws ι n => diff (binary S) b) a =
      (extreme (Fintype.card ι) S.card n (hits S a) : ℝ) /
        (Fintype.card ι).choose n := by
  have pos : 0 < (n : ℝ) * (Fintype.card ι - (n : ℝ)) :=
    mul_pos (by exact_mod_cast hn) (sub_pos.mpr (by exact_mod_cast hn'))
  rw [p,Fintype.card_coe,total,tail,extreme,← aggregate S n
    (fun j => |score (Fintype.card ι) S.card n (hits S a)| ≤ |score (Fintype.card ι) S.card n j|),
    ← byValue]
  congr 3
  refine filter_congr fun b _ => ?_
  rw [contrast S hn hn' a,contrast S hn hn' b,abs_div,abs_div,abs_of_pos pos,
    div_le_div_iff_of_pos_right pos]

end
end CausalEconometrics.Lottery
