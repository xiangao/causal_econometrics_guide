import ProfileInference.SynthRank

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def draws (ι : Type) [Fintype ι] (n : ℕ) := powersetCard n (univ : Finset ι)
def hits (S A : Finset ι) := (A ∩ S).card
def ways (N K n k : ℕ) := K.choose k * (N-K).choose (n-k)

omit [DecidableEq ι] in
theorem total (n : ℕ) : (draws ι n).card = (Fintype.card ι).choose n := by
  rw [draws,card_powersetCard,card_univ]

omit [DecidableEq ι] in
theorem inDraw {A : Finset ι} {n : ℕ} : A ∈ draws ι n ↔ A.card = n := by
  simp [draws,mem_powersetCard]

omit [Fintype ι] in
theorem split (S A : Finset ι) : (A ∩ S) ∪ (A \ S) = A := by
  ext i; simp

theorem join (S U V : Finset ι) (u : U ⊆ S) (v : V ⊆ Sᶜ) :
    (U ∪ V) ∩ S = U ∧ (U ∪ V) \ S = V ∧ Disjoint U V := by
  have e (i : ι) (hi : i ∈ V) : i ∉ S := mem_compl.mp (v hi)
  refine ⟨?_,?_,disjoint_left.mpr (fun i hi hv => e i hv (u hi))⟩
  · ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun hv => e i hv h.2),fun h => ⟨Or.inl h,u h⟩⟩
  · ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hu => h.2 (u hu)),fun h => ⟨Or.inr h,e i h⟩⟩

/-- Split the right-hand group into successes and failures.
Restricting k to 0,...,n avoids natural subtraction past the endpoint. -/
theorem splitSum (S : Finset ι) {k n : ℕ} (hk : k ≤ n) (f : Finset ι → ℝ) :
    ∑ A ∈ draws ι n with hits S A = k, f A =
    ∑ p ∈ powersetCard k S ×ˢ powersetCard (n-k) Sᶜ, f (p.1 ∪ p.2) := by
  refine sum_bij' (fun A _ => (A ∩ S,A \ S)) (fun p _ => p.1 ∪ p.2) ?_ ?_
    (fun A _ => split S A) ?_ (fun A _ => by rw [split])
  · intro A h
    obtain ⟨hn,hk⟩ := mem_filter.mp h
    have ha := inDraw.mp hn
    change (A ∩ S).card = k at hk
    have eq := card_sdiff_add_card_inter A S
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,hk⟩,
      mem_powersetCard.mpr ⟨fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2,by dsimp; omega⟩⟩
  · rintro ⟨U,V⟩ h
    simp only [mem_product,mem_powersetCard] at h
    obtain ⟨e,_,d⟩ := join S U V h.1.1 h.2.1
    exact mem_filter.mpr ⟨inDraw.mpr ((card_union_of_disjoint d).trans
      (by rw [h.1.2,h.2.2,Nat.add_sub_of_le hk])),show ((U ∪ V) ∩ S).card = k by rw [e,h.1.2]⟩
  · rintro ⟨U,V⟩ h
    simp only [mem_product,mem_powersetCard] at h
    obtain ⟨e,f,_⟩ := join S U V h.1.1 h.2.1
    exact Prod.ext e f

theorem fiber (S : Finset ι) {k n : ℕ} (hk : k ≤ n) :
    ((draws ι n).filter fun A => hits S A = k).card =
    ways (Fintype.card ι) S.card n k := by
  have e := splitSum S hk (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_product,card_powersetCard,card_compl] at e
  unfold ways
  exact_mod_cast e

theorem aggregate (S : Finset ι) (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((draws ι n).filter fun A => p (hits S A)).card =
    ∑ k ∈ range (n+1), if p k then ways (Fintype.card ι) S.card n k else 0 := by
  rw [card_eq_sum_card_fiberwise (f := hits S) (t := range (n+1)) (by
    intro A h
    have eq := inDraw.mp (mem_filter.mp h).1
    exact mem_range.mpr (Nat.lt_succ_of_le
      ((card_le_card (inter_subset_left (s₁ := A) (s₂ := S))).trans_eq eq)))]
  refine sum_congr rfl fun k hk => ?_
  rw [← fiber S (Nat.le_of_lt_succ (mem_range.mp hk)),filter_filter]
  by_cases hp : p k
  · rw [ite_eq_left hp]
    congr 1
    exact filter_congr fun A _ => ⟨And.right,fun e => ⟨e.symm ▸ hp,e⟩⟩
  · rw [ite_eq_right hp,card_eq_zero,filter_eq_empty_iff]
    exact fun A _ h => hp (h.2 ▸ h.1)

end
end CausalEconometrics.Lottery
