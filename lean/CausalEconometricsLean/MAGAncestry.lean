import CausalEconometricsLean.MAGAdjacency

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}

/-- A mark refers to the first argument of tip. A tail at x is
represented by an adjacency without an arrowhead at x. -/
structure Mixed (V : Type*) where
  edge : Graph V
  tip : Graph V

def Mixed.arrow (m : Mixed V) (a b : V) := m.edge a b ∧ ¬ m.tip a b

def project (g : Graph V) (O : Set V) : Mixed V where
  edge a b := a ∈ O ∧ b ∈ O ∧ a ≠ b ∧ Link g O a b
  tip a b := a ∈ O ∧ b ∈ O ∧ a ≠ b ∧ Link g O a b ∧ ¬ Anc g a b

theorem symmetric (e : (project g O).edge a b) : (project g O).edge b a :=
  ⟨e.2.1,e.1,Ne.symm e.2.2.1,e.2.2.2.symm⟩

theorem noBack {r : V → ℕ} (o : Ordered g r) (p : Anc g a b) (q : Anc g b a) : a = b := by
  rcases p.cases_head with e|⟨i,u,v⟩
  · exact e
  exact (not_le_of_gt (o u) (o.le (v.trans q))).elim

theorem arrow :
    (project g O).arrow a b ↔ (project g O).edge a b ∧ Anc g a b := by
  refine ⟨fun ⟨e,h⟩ => ⟨e,?_⟩,fun ⟨e,p⟩ => ⟨e,fun t => t.2.2.2.2 p⟩⟩
  by_contra no
  exact h ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,no⟩

theorem arrowAncestor (p : Anc (project g O).arrow a b) : Anc g a b := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (arrow.mp e).2

/-- Follow the path from an observed source. The last observed vertex
either is the current one or reaches it through hidden vertices. -/
theorem projectAnc (ha : a ∈ O) (hb : b ∈ O) (p : Anc g a b) :
    Anc (project g O).arrow a b := by
  have go : Anc (project g O).arrow a b ∨ (b ∉ O ∧
      ∃ i ∈ O, Anc (project g O).arrow a i ∧ Anc g i b ∧
      ∃ j, family g j i ∧ Joined g {u | Anc g u b} O j b) := by
    clear hb
    induction p with
    | refl => exact .inl .refl
    | @tail u v path e ih =>
      have hv : v ∈ {k | Anc g k v} := ReflTransGen.refl
      have prev : ∃ i ∈ O, Anc (project g O).arrow a i ∧ Anc g i v ∧
          ∃ j, family g j i ∧ Joined g {k | Anc g k v} O j v := by
        rcases ih with q|⟨no,i,oi,r,t,j,f,h⟩
        · have ou : u ∈ O := by
            rcases q.cases_tail with rfl|⟨_,_,s⟩
            · exact ha
            exact s.1.2.1
          exact ⟨u,ou,q,.single e,v,.inr e,.refl hv⟩
        have cl : Closed g {k | Anc g k u} := fun _ _ l r => ReflTransGen.head l r
        have w := h.enlarge (W := {k | Anc g k v}) (fun _ z => ReflTransGen.tail z e) cl
        exact ⟨i,oi,r,t.tail e,j,f,w.trans (.step w.right hv no (.inl rfl) (.inr e))⟩
      by_cases ov : v ∈ O
      · left
        obtain ⟨i,oi,r,t,j,f,h⟩ := prev
        by_cases ne : i = v
        · exact ne ▸ r
        have cl : Closed g {k | Anc g k v} := fun _ _ l z => ReflTransGen.head l z
        have l : Link g O i v :=
          ⟨j,v,f,.inl rfl,h.enlarge (fun _ z => .inr z) cl⟩
        exact r.tail (arrow.mpr ⟨⟨oi,ov,ne,l⟩,t⟩)
      exact .inr ⟨ov,prev⟩
  exact go.resolve_right (fun h => h.1 hb)

theorem ancestry (ha : a ∈ O) (hb : b ∈ O) :
    Anc (project g O).arrow a b ↔ Anc g a b :=
  ⟨arrowAncestor,projectAnc ha hb⟩

end CausalEconometrics.LatentDiscovery.Projection
