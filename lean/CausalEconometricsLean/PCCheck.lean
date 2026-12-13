import CausalEconometricsLean.PCRounds

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable [Fintype V] [DecidableEq V] (adj : V → V → Bool) (coll : V → V → V → Bool)

/-- Equivalence with exhaustive rank search, conditional on realizability.
Incompatible colliders make the universal search vacuously true. -/
theorem equivalent (symm : ∀ i j, adj i j = adj j i)
    {r : V → ℕ} (valid : matchesColliders (fun i j => adj i j) (fun i j k => coll i j k) r)
    (x y : V) :
    (x,y) ∈ arrows adj coll ↔ checkForcedArrow adj coll x y = true := by
  let G : SimpleGraph V := {
    Adj := fun i j => adj i j
    symm := fun i j h => (symm j i).trans h
    loopless := fun i h => (valid.1 i i h) rfl }
  let T := fun i j k => coll i j k = true
  have h : matchesColliders G.Adj T r := valid
  rw [computed,checkForcedArrowCorrect]
  have e := complete h x y
  simpa only [Derived,Arrow,G,T,Bool.not_eq_true] using e

theorem reversible (symm : ∀ i j, adj i j = adj j i)
    {r : V → ℕ} (valid : matchesColliders (fun i j => adj i j) (fun i j k => coll i j k) r)
    {x y : V} (xy : adj x y = true) :
    ((x,y) ∉ arrows adj coll ∧ (y,x) ∉ arrows adj coll) ↔
      ((∃ p, matchesColliders (fun i j => adj i j) (fun i j k => coll i j k) p ∧
        rankArrow (fun i j => adj i j) p x y) ∧
       (∃ p, matchesColliders (fun i j => adj i j) (fun i j k => coll i j k) p ∧
        rankArrow (fun i j => adj i j) p y x)) := by
  simp only [equivalent adj coll symm valid,Bool.not_eq_true]
  exact reversibleArrowCheck adj coll x y xy ((symm y x).trans xy)

end CausalEconometrics.Discovery.Propagation
