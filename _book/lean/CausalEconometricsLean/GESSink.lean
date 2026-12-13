import CausalEconometricsLean.GESPreserve

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {W : Finset V}

def Fixes (g h : Graph V) (W : Finset V) := ∀ ⦃i j⦄, j ∉ W → (g i j ↔ h i j)

def Sink (g : Graph V) (W : Finset V) (y : V) := ∀ ⦃v⦄, v ∈ W → ¬ g y v

noncomputable def children (g : Graph V) (W : Finset V) (y : V) : Finset V := by
  classical
  exact W.filter (g y)

theorem shrink (ord : Ordered g r) (pick : Choice g W t y z) :
    (children (turn g y z) W y).card < (children g W y).card := by
  classical
  apply Finset.card_lt_card
  constructor
  · intro v h
    obtain ⟨vw,e⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨vw,(fewer ord pick.child e).1⟩
  intro sub
  have e := sub (show z ∈ children g W y from Finset.mem_filter.mpr ⟨pick.inside,pick.child⟩)
  exact (fewer ord pick.child (Finset.mem_filter.mp e).2).2 rfl

theorem turnClosed (a : Closed g W) (hy : y ∈ W) (hz : z ∈ W) :
    Closed (turn g y z) W := by
  intro i j e hj
  rcases turnedFamily (.inr e : family (turn g y z) j i) with h|⟨_,h⟩
  · rcases h with rfl|p
    · exact hj
    · exact a p hj
  rcases h with (rfl|p)|(rfl|p)
  · exact hy
  · exact a p hy
  · exact hz
  · exact a p hz

/-- Make the last target vertex a sink inside W. Each turn removes
exactly one outgoing arrow from y and leaves all later families fixed. -/
theorem sink (inj : Function.Injective t) (initial : Initial W t) (last : Last W t y)
    (g : Graph V) (dag : DAG g) (a : Closed g W)
    (fit : Fits g h t W) (fixed : Fixes g h W) :
    ∃ k, ReflTransGen Move g k ∧ DAG k ∧ Closed k W ∧ Fits k h t W ∧
      Fixes k h W ∧ Sink k W y := by
  classical
  by_cases c : ∃ z ∈ W, g y z
  · obtain ⟨r,ord⟩ := dag
    obtain ⟨z,pick⟩ := choose ord a last inj c
    have p := pick.acyclic ord
    have new := flipped p (padded pick.child)
    have f : Fixes (turn g y z) h W := by
      intro i j hj
      exact (other (u := i) (v := j) (y := y) (z := z) (g := g) (fun e => hj (e.symm ▸ last.1)) (fun e => hj (e.symm ▸ pick.inside))).trans
        (fixed hj)
    obtain ⟨k,path,rest⟩ := sink inj initial last (turn g y z) new
      (turnClosed a last.1 pick.inside) (preserve pick last initial inj fit) f
    exact ⟨k,(pivotMoves pick.child p).trans path,rest⟩
  exact ⟨g,.refl,dag,a,fit,fixed,fun z hz e => c ⟨z,hz,e⟩⟩
termination_by (children g W y).card
decreasing_by exact shrink ord pick

end CausalEconometrics.Discovery.GES
