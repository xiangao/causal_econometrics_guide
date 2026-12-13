import CausalEconometricsLean.PCError

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

abbrev Entries (n : ℕ) := Array (Array (Option (Finset (Fin n))))

/-- Materialize each level before testing larger conditioning sets. -/
def tabulate {n : ℕ} (t : Table (Fin n)) : Entries n :=
  Array.ofFn (fun i => Array.ofFn (t i))

def lookup {n : ℕ} (s : Entries n) : Table (Fin n) :=
  fun x y => (s.getD x.val #[]).getD y.val none

theorem tabulateEq {n : ℕ} (t : Table (Fin n)) : lookup (tabulate t) = t := by
  funext x y
  simp [lookup,tabulate,Array.getD]

variable {n : ℕ} (ci : Test (Fin n)) (tests : List (Finset (Fin n)))

def saved : ℕ → Entries n
  | 0 => tabulate (search ci tests 0)
  | k+1 =>
    let old := lookup (saved k)
    tabulate fun x y =>
      match old x y with
      | some S => some S
      | none => tests.find? fun S => eligible ci old k x y S || eligible ci old k y x S

theorem savedEq (k : ℕ) : lookup (saved ci tests k) = search ci tests k := by
  induction k with
  | zero => exact tabulateEq _
  | succ k ih =>
    simp only [saved,tabulateEq,ih,search]
    funext x y
    cases search ci tests k x y <;> rfl

def classify [DecidableEq V] [Fintype V] (t : Table V) :=
  let adj := fun x y => (t x y).isNone
  let v := fun x y z => decide (x ≠ z ∧ adj x y = true ∧ adj y z = true ∧
    (t x z).any (fun S => decide (y ∉ S)) = true)
  arrows adj v

theorem classifyEq (k : ℕ) :
    classify (lookup (saved ci tests (k+1))) = oriented ci tests k := by
  rw [savedEq]
  rfl

end CausalEconometrics.Discovery.Propagation
