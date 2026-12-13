import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card

namespace CausalEconometrics.LatentDiscovery.PAG

variable {V : Type*}

variable [Fintype V] [DecidableEq V]
abbrev RelB (V : Type*) := V → V → Bool
abbrev Tests (V : Type*) := V → V → Finset V → Bool

def grow (e : RelB V) (U : Finset V) :=
  U ∪ Finset.univ.filter (fun j => ∃ i ∈ U, e i j = true)

theorem growIff {e : RelB V} {U : Finset V} {j : V} :
    j ∈ grow e U ↔ j ∈ U ∨ ∃ i ∈ U, e i j = true := by simp [grow]

theorem smaller (e : RelB V) (U : Finset V) (ne : grow e U ≠ U) :
    Fintype.card V - (grow e U).card < Fintype.card V - U.card := by
  have sub : U ⊆ grow e U := fun _ h => growIff.mpr (.inl h)
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩)
  have le := Finset.card_le_univ (grow e U)
  omega

def closure (e : RelB V) (U : Finset V) : Finset V :=
  let W := grow e U
  if _h : W = U then U else closure e W
termination_by Fintype.card V - U.card
decreasing_by exact smaller e U _h

def reach (e : RelB V) (i : V) : Finset V := closure e {i}

structure Code (V : Type*) where
  edge : RelB V
  tip : RelB V

def Code.arc (q : Code V) : RelB V := fun i j => q.edge i j && !q.tip i j

def parentsOf (q : Code V) (U : Finset V) :=
  closure (fun i j => q.arc j i) U

def ancestralCheck (q : Code V) :=
  decide (∀ i : V, let seen := reach q.arc i
    ∀ j : V, (q.tip i j = true ↔ q.edge i j = true ∧ j ∉ seen) ∧
      (q.arc j i = true → j ∉ seen))

def active (q : Code V) (A S : Finset V) : RelB V :=
  fun i j => decide (i ∈ A ∧ j ∈ A ∧ q.edge i j = true ∧
    (i ∉ S ∨ q.tip i j = true) ∧ (j ∉ S ∨ q.tip j i = true))

def separates (q : Code V) (x y : V) (S : Finset V) : Bool :=
  let A := parentsOf q (insert x (insert y S))
  decide (y ∉ reach (active q A S) x)

def agrees (q : Code V) (t : Tests V) :=
  decide (∀ i j, i ≠ j → q.edge i j = false →
    ∀ S, i ∉ S → j ∉ S → (separates q i j S = true ↔ t i j S = true))

def bones (t : Tests V) : RelB V := fun i j =>
  decide (i ≠ j ∧ ∀ S, i ∉ S → j ∉ S → t i j S = false)

/-- R0 can fix some of the arrowheads before enumerating completions. -/
def seed (e : RelB V) (t : Tests V) (i j : V) : Bool :=
  decide (∃ k, j ≠ k ∧ e i k = true ∧ ∃ S, j ∉ S ∧ k ∉ S ∧ i ∉ S ∧ t j k S = true)

def unknown (e : RelB V) (t : Tests V) (nodes : List V) :=
  (nodes.flatMap (fun i => nodes.map (fun j => (i,j)))).filter
    (fun p => e p.1 p.2 && !seed e t p.1 p.2)

def assign (a : RelB V) (p : V × V) (v : Bool) : RelB V :=
  fun i j => if (i,j) = p then v else a i j

def choices : List (V × V) → RelB V → List (RelB V)
  | [], a => [a]
  | p :: rest, a => choices rest (assign a p false) ++ choices rest (assign a p true)

def search (e : RelB V) (t : Tests V) (nodes : List V) :=
  (choices (unknown e t nodes) e).filter fun h =>
    ancestralCheck (Code.mk e h) && agrees (Code.mk e h) t

/-- At i on i-j. Zero denotes no edge, one a circle, two an arrowhead
and three a tail. Transpose when passing to pcalg. -/
def mark (e : RelB V) (models : List (RelB V)) (i j : V) : Nat :=
  if !e i j then 0
  else if models.all (fun h => h i j) then 2
  else if models.all (fun h => !h i j) then 3
  else 1

end CausalEconometrics.LatentDiscovery.PAG
