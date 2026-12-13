import CausalEconometricsLean.MAGRoot

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

/- Colombo et al. (2012), Example 2. Vertices 6 and 7 are hidden.
Vertex 0 is isolated until the second graph adds a third common cause. -/
namespace Example

abbrev Node := Fin 8

def arcs : List (Node × Node) :=
  [(3,2),(3,4),(6,2),(6,1),(7,4),(7,5),(2,5),(4,1)]

abbrev graph : Graph Node := fun i j => (i,j) ∈ arcs

def observed : Set Node := {i | 1 ≤ i ∧ i ≤ 5}

def required : Set Node := {i | i = 2 ∨ i = 3 ∨ i = 4}

theorem dag : DAG graph := by
  refine ⟨fun i => if i = 1 ∨ i = 5 then 2 else if i = 2 ∨ i = 4 then 1 else 0,?_⟩
  unfold Ordered graph
  decide

theorem enough : Cut graph required 1 5 := by
  refine ⟨Set.univ,fun i => i = 1 ∨ i = 6,fun _ _ _ _ => trivial,trivial,trivial,
    Set.subset_univ _,.inl rfl,by decide,?_⟩
  unfold family graph required
  simp only [Set.mem_univ,Set.mem_setOf_eq,true_implies]
  decide +kernel

/-- Every observed separator must contain all three other vertices.
Hidden 6 joins the families of 1 and 2. Hidden 7 joins those of 4 and 5. -/
theorem necessary {S : Set Node} (ok : Legal observed 1 5 S) (s : Cut graph S 1 5) :
    required ⊆ S := by
  obtain ⟨U,L,cl,h1,h5,_,l,r,uni⟩ := s
  have h2 := cl (show graph 2 5 by decide) h5
  have h4 := cl (show graph 4 1 by decide) h1
  have n6 : (6 : Node) ∉ S := fun h => absurd (ok.1 h) (by simp [observed])
  have n7 : (7 : Node) ∉ S := fun h => absurd (ok.1 h) (by simp [observed])
  have left : L 6 := (uni h1 (.inl rfl) (.inr (by decide)) ok.2.1 n6).mp l
  have right : ¬ L 7 := mt (uni h5 (.inr (by decide)) (.inl rfl) n7 ok.2.2).mp r
  intro i hi
  by_contra no
  change i = 2 ∨ i = 3 ∨ i = 4 at hi
  rcases hi with rfl|rfl|rfl
  · have p : L 2 := (uni h2 (.inr (by decide)) (.inl rfl) n6 no).mp left
    exact r ((uni h5 (.inr (by decide)) (.inl rfl) no ok.2.2).mp p)
  · have p : L 3 := (uni h2 (.inr (by decide)) (.inr (by decide)) n6 no).mp left
    exact right ((uni h4 (.inr (by decide)) (.inr (by decide)) no n7).mp p)
  have p : L 4 := (uni h1 (.inl rfl) (.inr (by decide)) ok.2.1 no).mp l
  exact right ((uni h4 (.inl rfl) (.inr (by decide)) no n7).mp p)

theorem uniqueSeparator {S : Set Node} (ok : Legal observed 1 5 S) :
    Cut graph S 1 5 ↔ S = required := by
  refine ⟨fun s => Set.Subset.antisymm ?_ (necessary ok s),fun e => e.symm ▸ enough⟩
  intro i hi
  have range := ok.1 hi
  have ne1 : i ≠ 1 := fun e => ok.2.1 (e ▸ hi)
  have ne5 : i ≠ 5 := fun e => ok.2.2 (e ▸ hi)
  change 1 ≤ i ∧ i ≤ 5 at range
  change i = 2 ∨ i = 3 ∨ i = 4
  have enum : ∀ j : Node, (1 ≤ j ∧ j ≤ 5) → j ≠ 1 → j ≠ 5 →
      j = 2 ∨ j = 3 ∨ j = 4 := by decide
  exact enum i range ne1 ne5

def extra : Graph Node := fun i j => graph i j ∨ (i = 0 ∧ (j = 1 ∨ j = 5))

theorem noLonger {S : Set Node} (ok : Legal observed 1 5 S) :
    ¬ Cut extra S 1 5 := by
  rintro ⟨U,L,_,h1,h5,_,l,r,uni⟩
  have n : (0 : Node) ∉ S := fun h => absurd (ok.1 h) (by simp [observed])
  have p : L 0 := (uni h1 (.inl rfl) (.inr (.inr ⟨rfl,.inl rfl⟩)) ok.2.1 n).mp l
  exact r ((uni h5 (.inr (.inr ⟨rfl,.inr rfl⟩)) (.inl rfl) n ok.2.2).mp p)

end Example

end CausalEconometrics.LatentDiscovery.Projection
