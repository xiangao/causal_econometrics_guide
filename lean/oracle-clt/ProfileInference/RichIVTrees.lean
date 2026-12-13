import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

/-- Numeric splits in the chapter's one-variable regression forest. -/
inductive Tree where
  | leaf (b : ℝ)
  | branch (t : ℝ) (left right : Tree)

namespace Tree

def depth : Tree → ℕ
  | .leaf _ => 0
  | .branch _ l r => max l.depth r.depth + 1

def cuts : Tree → Finset ℝ
  | .leaf _ => ∅
  | .branch t l r => insert t (l.cuts ∪ r.cuts)

def eval : Tree → ℝ → ℝ
  | .leaf b => fun _ => b
  | .branch t l r => fun x => if x ≤ t then l.eval x else r.eval x

theorem capacity (T : Tree) : T.cuts.card < 2^T.depth := by
  induction T with
  | leaf => simp [cuts,depth]
  | branch t l r hl hr =>
    have a := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left l.depth r.depth)
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right l.depth r.depth)
    rw [cuts,depth,pow_succ]
    have h := card_insert_le t (l.cuts ∪ r.cuts)
    have k := card_union_le l.cuts r.cuts
    omega

theorem same (T : Tree) {x y : ℝ} (eq : ∀ t ∈ T.cuts, x ≤ t ↔ y ≤ t) :
    T.eval x = T.eval y := by
  induction T with
  | leaf => rfl
  | branch t l r hl hr =>
    simp only [eval,eq t (by simp [cuts]),hl (fun s h => eq s (by simp [cuts,h])),
      hr (fun s h => eq s (by simp [cuts,h]))]

end Tree

structure Forest (k d : ℕ) where
  tree : Fin k → Tree
  cap : ∀ j, (tree j).depth ≤ d

namespace Forest
variable {k d : ℕ} (F : Forest k d)

def predict (x : ℝ) := (∑ j, (F.tree j).eval x) / (k:ℝ)
def splits := univ.biUnion (fun j => (F.tree j).cuts)
def above (x : ℝ) := F.splits.filter (fun t => x ≤ t)

theorem budget : F.splits.card ≤ k*(2^d-1) := by
  refine card_biUnion_le.trans ?_
  have h (j : Fin k) : (F.tree j).cuts.card ≤ 2^d-1 :=
    Nat.le_sub_one_of_lt (lt_of_lt_of_le (F.tree j).capacity
      (Nat.pow_le_pow_right (by decide) (F.cap j)))
  simpa using sum_le_sum (s := univ) (fun j _ => h j)

theorem cells {x y : ℝ} (h : (F.above x).card = (F.above y).card) :
    F.predict x = F.predict y := by
  have eq : F.above x = F.above y := by
    have anti {u v : ℝ} (e : u ≤ v) : F.above v ⊆ F.above u := by
      intro t ht
      have r := mem_filter.mp ht
      exact mem_filter.mpr ⟨r.1,e.trans r.2⟩
    rcases le_total x y with e|e
    · exact (eq_of_subset_of_card_le
        (anti e) h.le).symm
    · exact eq_of_subset_of_card_le
        (anti e) h.ge
  unfold predict
  congr 1
  apply sum_congr rfl
  intro j _
  apply Tree.same
  intro t ht
  have hm : t ∈ F.splits := mem_biUnion.mpr ⟨j,mem_univ _,ht⟩
  have iff : t ∈ F.above x ↔ t ∈ F.above y := by rw [eq]
  simpa [above,hm] using iff

def index (x : ℝ) : Fin (k*(2^d-1)+1) :=
  ⟨(F.above x).card,Nat.lt_succ_of_le ((card_filter_le _ _).trans F.budget)⟩

end Forest

end
end CausalEconometrics.RichIV
