import CausalEconometricsLean.PAGReach

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

def Code.read (q : Code V) : Mixed V where
  edge i j := q.edge i j
  tip i j := q.tip i j

theorem arcEq (q : Code V) :
    (fun i j => q.arc i j = true) = q.read.arrow := by
  funext i j
  apply propext
  simp [Code.arc,Code.read,Mixed.arrow]

variable [Fintype V] [DecidableEq V] {q : Code V} {x y i j : V} {U S : Finset V}

theorem parentsSpec (q : Code V) (U : Finset V) :
    U ⊆ parentsOf q U ∧ Closed q.read.arrow ↑(parentsOf q U) ∧
    ∀ W, Closed q.read.arrow W → ↑U ⊆ W → ↑(parentsOf q U) ⊆ W := by
  obtain ⟨sub,fixed,paths⟩ := closeSpec (fun i j => q.arc j i) U
  refine ⟨sub,?_,?_⟩
  · intro i j e hj
    change i ∈ closure (fun a b => q.arc b a) U
    rw [← fixed]
    rw [← arcEq q] at e
    exact growIff.mpr (.inr ⟨j,hj,e⟩)
  intro W cl incl j hj
  obtain ⟨i,hi,p⟩ := paths j hj
  clear hj
  induction p with
  | refl => exact incl hi
  | tail _ e ih =>
    apply cl _ ih
    rw [← arcEq q]
    exact e

theorem ancestralIff (q : Code V) (loopless : ∀ i, ¬ q.read.edge i i) : ancestralCheck q = true ↔ Ancestral q.read := by
  simp only [ancestralCheck,decide_eq_true_eq,reaches,arcEq]
  constructor
  · intro h
    refine ⟨?_,fun i j => (h i j).1⟩
    intro i j p r
    rcases r.cases_head with eq|⟨k,e,z⟩
    · exact eq.symm
    have t : q.arc j k = true := by
      change (fun a b => q.arc a b = true) j k
      rw [arcEq];exact e
    exact ((h k j).2 t (z.trans p)).elim
  intro a i j
  refine ⟨a.marks i j,?_⟩
  intro e p
  have arc : q.read.arrow j i := by rw [← arcEq];exact e
  have eq := a.anti p (.single arc)
  subst j
  exact loopless i arc.1

end CausalEconometrics.LatentDiscovery.PAG
