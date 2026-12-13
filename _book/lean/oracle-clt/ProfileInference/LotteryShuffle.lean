import ProfileInference.LotteryBinary

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ}
open Synthetic.Assignment

def relabel (a : draws ι n) (e : Equiv.Perm ι) : draws ι n :=
  ⟨a.val.map e.toEmbedding,inDraw.mpr (by rw [card_map,inDraw.mp a.property])⟩

omit [DecidableEq ι] in
theorem action (a : draws ι n) (e f : Equiv.Perm ι) :
    relabel a (e * f) = relabel (relabel a f) e := by
  apply Subtype.ext
  simp only [relabel,map_map]
  rfl

theorem sameCount (a b c : draws ι n) :
    (univ.filter fun e => relabel a e = b).card =
    (univ.filter fun e => relabel a e = c).card := by
  obtain ⟨g,hg⟩ := Equiv.Perm.exists_map_finset_eq b.val c.val
    ((inDraw.mp b.property).trans (inDraw.mp c.property).symm)
  have h : relabel b g = c := Subtype.ext hg
  have inv : relabel c g⁻¹ = b := by
    rw [← h,← action,inv_mul_cancel]
    apply Subtype.ext
    change b.val.map (Function.Embedding.refl ι) = b.val
    exact map_refl
  refine card_bij' (fun e _ => g * e) (fun e _ => g⁻¹ * e) ?_ ?_
    (fun _ _ => inv_mul_cancel_left _ _) (fun _ _ => mul_inv_cancel_left _ _)
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,by rw [action,(mem_filter.mp he).2,h]⟩
  · intro e he
    exact mem_filter.mpr ⟨mem_univ _,by rw [action,(mem_filter.mp he).2,inv]⟩

/-- Shuffling the observed labels induces the uniform measure over subsets
of fixed size, even though many shuffles give the same subset. -/
theorem countEvent (a : draws ι n) (E : Finset (draws ι n)) :
    (univ.filter fun e => relabel a e ∈ E).card =
      E.card * (univ.filter fun e => relabel a e = a).card := by
  rw [card_eq_sum_card_fiberwise (f := relabel a) (t := E) (by
    intro e he; exact (mem_filter.mp he).2)]
  rw [← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun b hb => ?_
  rw [← sameCount a b a,filter_filter]
  congr 1
  exact filter_congr fun e _ => ⟨And.right,fun h => ⟨h.symm ▸ hb,h⟩⟩

theorem shuffle (a : draws ι n) (s : draws ι n → ℝ) :
    ((univ.filter fun e => relabel a e ∈ tail s a).card : ℝ) / Fintype.card (Equiv.Perm ι) =
    p s a := by
  have h := countEvent a univ
  simp only [mem_univ,filter_true,card_univ] at h
  have : Nonempty (draws ι n) := ⟨a⟩
  rw [p,div_eq_div_iff (by positivity) (by positivity),countEvent,h]
  push_cast
  ring

end
end CausalEconometrics.Lottery
