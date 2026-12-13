import CausalEconometricsLean.PCSearch

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable [DecidableEq V] (ci : Test V) (tests : List (Finset V)) (k : ℕ)

def mark (x y z : V) : Bool :=
  decide (x ≠ z ∧ skeleton ci tests k x y = true ∧ skeleton ci tests k y z = true ∧
    (search ci tests (k+1) x z).any (fun S => decide (y ∉ S)) = true)

theorem excludes (a : Option (Finset V)) (y : V) :
    a.any (fun S => decide (y ∉ S)) = true ↔ ∃ S, a = some S ∧ y ∉ S := by
  cases a <;> simp

variable [Fintype V] {d : V → V → Prop} [DecidableRel d]
  (oracle : Exact ci d) (all : ∀ S, S ∈ tests)
  {r : V → ℕ} (topo : ∀ i j, d i j → r i < r j)
  (degree : ∀ a, (Finset.univ.filter (fun w => d w a)).card ≤ k)

omit [DecidableEq V] [Fintype V] [DecidableRel d] in
theorem noCycle (h : ∀ i j, d i j → r i < r j) (v : V) : ¬ Relation.TransGen d v v := by
  have path {a b : V} (e : Relation.TransGen d a b) : r a < r b := by
    induction e with
    | single t => exact h _ _ t
    | tail _ t ih => exact ih.trans (h _ _ t)
  exact fun e => (Nat.lt_irrefl _) (path e)

include oracle all topo degree

theorem compatible :
    matchesColliders (fun x y => skeleton ci tests k x y) (fun i j l => mark ci tests k i j l) r := by
  have sk := recovered ci tests oracle all (noCycle topo) k degree
  have eq (i j : V) : rankArrow (fun x y => skeleton ci tests k x y) r i j ↔ d i j := by
    unfold rankArrow
    simp only [sk]
    exact (rankedDAGOrientation d r topo i j).symm
  constructor
  · intro i j e
    rcases (sk i j).mp e with h|h
    · exact (topo i j h).ne
    · exact (topo j i h).ne'
  intro i j l
  rw [eq,eq]
  simp only [mark,decide_eq_true_eq,excludes]
  by_cases il : i = l
  · simp [il]
  have middle (ij : d i j ∨ d j i) (jl : d j l ∨ d l j) (S : Finset V)
      (e : search ci tests (k+1) i l = some S) : (d i j ∧ d l j) ↔ j ∉ S := by
    rcases stored ci tests (k+1) i l il S e with a|b
    · exact pcSeparatorCollider d S i j l ij jl ((oracle _ _ _).mp a)
    · rw [and_comm]
      exact pcSeparatorCollider d S l j i jl.symm ij.symm ((oracle _ _ _).mp b)
  constructor
  · rintro ⟨_,ij,jl,S,h,absent⟩
    exact ⟨il,by simp [skeleton,h],(middle ((sk _ _).mp ij) ((sk _ _).mp jl) S h).mpr absent⟩
  rintro ⟨_,no,ij,lj⟩
  have a : d i j ∨ d j i := Or.inl ij
  have b : d j l ∨ d l j := Or.inr lj
  refine ⟨il,(sk _ _).mpr a,(sk _ _).mpr b,?_⟩
  cases h : search ci tests (k+1) i l with
  | none => exact (no (by simp [skeleton,h])).elim
  | some S => exact ⟨S,rfl,(middle a b S h).mp ⟨ij,lj⟩⟩

end CausalEconometrics.Discovery.Propagation
