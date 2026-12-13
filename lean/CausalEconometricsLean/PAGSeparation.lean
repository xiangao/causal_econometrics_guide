import CausalEconometricsLean.PAGAncestor

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable [Fintype V] [DecidableEq V] {q : Code V} {x y i j : V} {U S : Finset V}

theorem separationIff (sym : ∀ ⦃i j⦄, q.read.edge i j → q.read.edge j i) :
    separates q x y S = true ↔ Separated q.read Set.univ ↑S x y := by
  let A := parentsOf q (insert x (insert y S))
  let e := active q A S
  obtain ⟨sub,cl,minimal⟩ := parentsSpec q (insert x (insert y S))
  have hx : x ∈ A := sub (by simp)
  have hy : y ∈ A := sub (by simp)
  have hs : S ⊆ A := fun _ h => sub (by simp [h])
  change decide (y ∉ reach e x) = true ↔ _
  rw [decide_eq_true_eq,reaches]
  constructor
  · intro no
    refine ⟨↑A,Anc (fun i j => e i j = true) x,Set.subset_univ _,cl,hx,hy,hs,.refl,no,?_⟩
    intro i j hi hj ij l r
    exact ⟨fun p => p.tail (decide_eq_true ⟨hi,hj,ij,l,r⟩),
      fun p => p.tail (decide_eq_true ⟨hj,hi,sym ij,r,l⟩)⟩
  rintro ⟨W,L,_,closed,u,v,w,pos,neg,pa⟩ path
  have inc : (↑A : Set V) ⊆ W := by
    apply minimal _ closed
    simp only [Finset.coe_insert,Set.insert_subset_iff]
    exact ⟨u,v,w⟩
  apply neg
  suffices go : ∀ k, Anc (fun i j => e i j = true) x k → L k from go _ path
  intro k p
  induction p with
  | refl => exact pos
  | tail _ ij ih =>
    simp only [e,active,decide_eq_true_eq] at ij
    exact (pa (inc ij.1) (inc ij.2.1) ij.2.2.1 ij.2.2.2.1 ij.2.2.2.2).mp ih

end CausalEconometrics.LatentDiscovery.PAG
