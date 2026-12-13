import CausalEconometricsLean.PAGUncovered
import CausalEconometricsLean.PAGCore

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable [Fintype V] [DecidableEq V]

theorem closeSpec (e : RelB V) (U : Finset V) :
    U ⊆ closure e U ∧ grow e (closure e U) = closure e U ∧
    ∀ j ∈ closure e U, ∃ i ∈ U, Anc (fun a b => e a b = true) i j := by
  rw [closure]
  split
  · exact ⟨Finset.Subset.refl _,by assumption,fun j h => ⟨j,h,.refl⟩⟩
  obtain ⟨sub,fixed,paths⟩ := closeSpec e (grow e U)
  refine ⟨fun _ h => sub (growIff.mpr (.inl h)),fixed,?_⟩
  intro j hj
  obtain ⟨i,h,p⟩ := paths j hj
  rcases growIff.mp h with old|⟨a,ha,edge⟩
  · exact ⟨i,old,p⟩
  exact ⟨a,ha,p.head edge⟩
termination_by Fintype.card V - U.card
decreasing_by exact smaller e U (by assumption)

theorem reaches (e : RelB V) (i j : V) :
    j ∈ reach e i ↔ Anc (fun a b => e a b = true) i j := by
  obtain ⟨sub,same,paths⟩ := closeSpec e {i}
  constructor
  · intro h
    obtain ⟨x,hx,p⟩ := paths _ h
    exact Finset.mem_singleton.mp hx ▸ p
  intro path
  unfold reach
  induction path with
  | refl => exact sub (Finset.mem_singleton_self i)
  | tail _ edge ih =>
    rw [← same]
    exact growIff.mpr (.inr ⟨_,ih,edge⟩)

end CausalEconometrics.LatentDiscovery.PAG
