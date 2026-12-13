import CausalEconometricsLean.PCComplete

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable [Fintype V] [DecidableEq V] (adj : V → V → Bool) (coll : V → V → V → Bool)

def enabled (s : Finset (V × V)) (u v : V) : Prop :=
  (∃ w, coll u v w = true ∨ coll w v u = true) ∨
  (adj u v = true ∧ (
    (∃ w, (w,u) ∈ s ∧ w ≠ v ∧ adj w v = false ∧ coll w u v = false) ∨
    (∃ w, (u,w) ∈ s ∧ (w,v) ∈ s) ∨
    (∃ w z, (w,v) ∈ s ∧ (z,v) ∈ s ∧ adj w u = true ∧ adj z u = true ∧
      w ≠ z ∧ adj w z = false ∧ coll w u z = false)))

def step (s : Finset (V × V)) : Finset (V × V) := by
  letI : DecidablePred (fun e : V × V => enabled adj coll s e.1 e.2) :=
    fun e => by unfold enabled; infer_instance
  exact s ∪ Finset.univ.filter (fun e => enabled adj coll s e.1 e.2)

theorem stepIff (s : Finset (V × V)) (x y : V) :
    (x,y) ∈ step adj coll s ↔ (x,y) ∈ s ∨ enabled adj coll s x y := by
  simp [step]

theorem decrease (s : Finset (V × V)) (ne : step adj coll s ≠ s) :
    Fintype.card (V × V) - (step adj coll s).card < Fintype.card (V × V) - s.card := by
  have sub : s ⊆ step adj coll s := by unfold step; exact Finset.subset_union_left
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)
  have le := Finset.card_le_univ (step adj coll s)
  omega

/-- Apply all rules in parallel until no additional arrow is inferred. -/
def saturate (s : Finset (V × V)) : Finset (V × V) :=
  if _h : step adj coll s = s then s else saturate (step adj coll s)
termination_by Fintype.card (V × V) - s.card
decreasing_by exact decrease adj coll s _h

theorem fixed (s : Finset (V × V)) :
    step adj coll (saturate adj coll s) = saturate adj coll s := by
  rw [saturate]
  split
  · assumption
  · exact fixed (step adj coll s)
termination_by Fintype.card (V × V) - s.card
decreasing_by exact decrease adj coll s (by assumption)

abbrev Derived := PCOrientation (fun u v => ∃ w, coll u v w = true ∨ coll w v u = true)
  (fun u v => adj u v = true) (fun u v w => u ≠ w ∧ adj u w = false ∧ coll u v w = false)

theorem justified (s : Finset (V × V))
    (hs : ∀ u v, (u,v) ∈ s → Derived adj coll u v) :
    ∀ x y, (x,y) ∈ saturate adj coll s → Derived adj coll x y := by
  rw [saturate]
  split
  · exact hs
  · apply justified (step adj coll s)
    intro u v e
    rcases (stepIff adj coll s u v).mp e with old|seed|⟨edge,rule⟩
    · exact hs u v old
    · exact .seed seed
    rcases rule with ⟨w,h,t⟩|⟨w,h,k⟩|⟨w,z,h,k,i,j,t⟩
    · exact .r1 (hs _ _ h) edge t
    · exact .r2 (hs _ _ h) (hs _ _ k) edge
    · exact .r3 (hs _ _ h) (hs _ _ k) edge i j t
termination_by Fintype.card (V × V) - s.card
decreasing_by exact decrease adj coll s (by assumption)

def arrows := saturate adj coll ∅

theorem computed (x y : V) : (x,y) ∈ arrows adj coll ↔ Derived adj coll x y := by
  have useRule {u v : V} (h : enabled adj coll (arrows adj coll) u v) :
      (u,v) ∈ arrows adj coll := by
    have e := (stepIff adj coll _ u v).mpr (Or.inr h)
    unfold arrows at e ⊢
    rwa [fixed] at e
  constructor
  · exact justified adj coll ∅ (by simp) x y
  intro d
  induction d with
  | seed seed => exact useRule (Or.inl seed)
  | r1 _ edge t ih => exact useRule (.inr ⟨edge,.inl ⟨_,ih,t⟩⟩)
  | r2 _ _ edge i j => exact useRule (.inr ⟨edge,.inr (.inl ⟨_,i,j⟩)⟩)
  | r3 _ _ edge a b t i j => exact useRule (.inr ⟨edge,.inr (.inr ⟨_,_,i,j,a,b,t⟩)⟩)

end CausalEconometrics.Discovery.Propagation
