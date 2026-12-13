import CausalEconometricsLean.PCOracle

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable [DecidableEq V] [Fintype V] (ci : Test V) (tests : List (Finset V)) (k : ℕ)

def oriented := arrows (skeleton ci tests k) (mark ci tests k)

def adjacent (d : V → V → Prop) (x y : V) := d x y ∨ d y x

def collider (d : V → V → Prop) (x y z : V) :=
  x ≠ z ∧ ¬ adjacent d x z ∧ d x y ∧ d z y

variable {d : V → V → Prop} [DecidableRel d]
  (oracle : Exact ci d) (all : ∀ S, S ∈ tests)
  {r : V → ℕ} (topo : ∀ i j, d i j → r i < r j)
  (degree : ∀ a, (Finset.univ.filter (fun w => d w a)).card ≤ k)

include oracle all topo degree

/-- All three stages of PC-stable with a graphical separation oracle.
The output contains both the true skeleton and precisely the arrows
common to the true skeleton-and-collider class. -/
theorem oraclePC (x y : V) :
    (skeleton ci tests k x y = true ↔ adjacent d x y) ∧
    ((x,y) ∈ oriented ci tests k ↔
      ∀ q, matchesColliders (adjacent d) (collider d) q → rankArrow (adjacent d) q x y) := by
  have h := compatible ci tests k oracle all topo degree
  have sk := recovered ci tests oracle all (noCycle topo) k degree
  have symm (a b : V) : skeleton ci tests k a b = skeleton ci tests k b a := by
    apply Bool.eq_iff_iff.mpr
    rw [sk,sk,or_comm]
  refine ⟨sk x y,?_⟩
  rw [oriented,equivalent _ _ symm h,checkForcedArrowCorrect]
  have e : (fun i j => skeleton ci tests k i j = true) = adjacent d :=
    funext fun i => funext fun j => propext (sk i j)
  rw [e] at h ⊢
  have col : (fun i j l => mark ci tests k i j l = true) = collider d := by
    funext i j l
    apply propext
    apply (h.2 i j l).trans
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr (rankedDAGOrientation d r topo i j).symm (rankedDAGOrientation d r topo l j).symm
  rw [col]

end CausalEconometrics.Discovery.Propagation
