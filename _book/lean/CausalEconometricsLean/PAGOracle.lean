import CausalEconometricsLean.PAGRestrict

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {W : Type*} {σ : W → V} {m : Mixed V} {i j : W} {S : Set W}
variable {g : Graph V}

/-- The input table uses labels W, even when the full graph lives on
a larger type V and observed nodes do not have consecutive indices. -/
def observedLaw (g : Graph V) (σ : W → V) (i j : W) (U : Set W) :=
  Cut g (σ '' U) (σ i) (σ j)

theorem observedFits (dag : DAG g) (inj : Function.Injective σ) :
    Fits Set.univ (observedLaw g σ) (relabel (project g (Set.range σ)) σ) := by
  have h := faithfulProjection (O := Set.range σ) dag
  refine ⟨relabelMax inj h.max,relabelAnc inj h.anc,?_⟩
  intro a b U _ _ ne ok
  rw [relabelSep inj h.max]
  apply projection dag (Set.mem_range_self a) (Set.mem_range_self b)
  exact ⟨Set.image_subset_range _ _,fun ⟨_,p,q⟩ => ok.2.1 (inj q ▸ p),
    fun ⟨_,p,q⟩ => ok.2.2 (inj q ▸ p)⟩

variable [Fintype W] [DecidableEq W]

def classify (t : Tests W) (nodes : List W) :=
  let e := bones t
  mark e (search e t nodes)

/-- Every endpoint of the no-selection PAG, including witnesses for
each unresolved mark, from all legal observed conditional independences. -/
theorem oraclePAG (dag : DAG g) (inj : Function.Injective σ)
    (t : Tests W) (table : Observes t (observedLaw g σ))
    (nodes : List W) (cover : ∀ i, i ∈ nodes) (i j : W) :
    let k := classify t nodes i j
    (k = 0 ↔ ¬ (project g (Set.range σ)).edge (σ i) (σ j)) ∧
    (k = 1 ↔ Circle Set.univ (observedLaw g σ) i j) ∧
    (k = 2 ↔ Head Set.univ (observedLaw g σ) i j) ∧
    (k = 3 ↔ Tail Set.univ (observedLaw g σ) i j) := by
  have f := observedFits dag inj
  exact markSpec cover f (bonesEq f table) table i j

end CausalEconometrics.LatentDiscovery.PAG
