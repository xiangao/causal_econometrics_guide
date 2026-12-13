import CausalEconometricsLean.PAGOracle

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {O S : Set V} {a b c d i j k x y u v w : V}
variable {m n : Mixed V} {T : V → V → Set V → Prop}
variable {g : Graph V}

/-- A chain joining the families of incomparable endpoints must pass
from the ancestors of x to those of y through a hidden common ancestor. -/
theorem commonCause (p : Joined g (pair g x y) O x y) (no : ¬ Anc g y x) :
    ∃ v, v ∉ O ∧ Anc g v x ∧ Anc g v y := by
  by_contra none
  have go {w} (q : ReflTransGen (overlap g (pair g x y) O) x w) : Anc g w x := by
    induction q with
    | refl => exact .refl
    | tail _ e ih =>
      obtain ⟨_,h,v,hidden,l,r⟩ := e
      rcases h with a|a
      · exact a
      exact (none ⟨v,hidden,(famAnc l).trans ih,(famAnc r).trans a⟩).elim
  exact no (go p.path)

theorem bidirected (dag : DAG g) (left : (project g O).tip x y)
    (right : (project g O).tip y x) :
    (¬ Anc g x y ∧ ¬ Anc g y x) ∧
    (∃ v, v ∉ O ∧ Anc g v x ∧ Anc g v y) ∧
    ∀ S, Legal O x y S → ¬ Cut g S x y := by
  obtain ⟨_,o⟩ := dag
  obtain ⟨_,_,_,link,nx⟩ := left
  have ny := right.2.2.2.2
  refine ⟨⟨nx,ny⟩,?_,fun _ s => link.connected s⟩
  obtain ⟨a,b,f,h,p⟩ := link
  have ax := familyAtHead o nx f p.left
  have byEq := familyAtHead o ny h (Or.symm p.right)
  subst a;subst b
  exact commonCause p ny

/-- For a faithful oracle table on observed labels, a double head
certifies a hidden common ancestor in every generating DAG giving that
table. An extra edge in a coarser skeleton has no such guarantee. -/
theorem invariantDouble {W : Type*} {σ : W → V} {a b : W}
    (dag : DAG g) (inj : Function.Injective σ)
    (l : Head Set.univ (observedLaw g σ) a b)
    (r : Head Set.univ (observedLaw g σ) b a) :
    ∃ v, v ∉ Set.range σ ∧ Anc g v (σ a) ∧ Anc g v (σ b) := by
  have f := observedFits dag inj
  exact (bidirected (O := Set.range σ) (x := σ a) (y := σ b) dag (l f) (r f)).2.1

end CausalEconometrics.LatentDiscovery.PAG
