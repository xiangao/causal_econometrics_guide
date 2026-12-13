import CausalEconometricsLean.PCCheck

namespace CausalEconometrics.Discovery.Propagation

variable {V : Type*}

variable [DecidableEq V]
abbrev Table (V : Type*) := V → V → Option (Finset V)
abbrev Test (V : Type*) := V → V → Finset V → Bool

variable (ci : Test V) (tests : List (Finset V))

def eligible (old : Table V) (k : ℕ) (x y : V) (S : Finset V) : Bool :=
  decide (S.card = k ∧ (∀ w ∈ S, old x w = none ∧ w ≠ y) ∧ ci x y S = true)

/-- A surviving adjacency is none. A deletion stores its witness forever.
Each level reads the table as it stood before the first test of that size. -/
def search : ℕ → Table V
  | 0 => fun x y => if x = y then some ∅ else none
  | k+1 => fun x y =>
    let old := search k
    match old x y with
    | some S => some S
    | none => tests.find? fun S => eligible ci old k x y S || eligible ci old k y x S

def remains (k : ℕ) (x y : V) := search ci tests k x y = none

omit [DecidableEq V] in
def Exact (ci : Test V) (d : V → V → Prop) :=
  ∀ x y S, ci x y S = true ↔
    ¬ ∃ z, (d x z ∨ d z x) ∧ OpenWalkFrom d (↑S) x z y

theorem stored (k : ℕ) (x y : V) (ne : x ≠ y) (S : Finset V)
    (h : search ci tests k x y = some S) : ci x y S = true ∨ ci y x S = true := by
  induction k generalizing S with
  | zero => simp [search,ne] at h
  | succ k ih =>
    rw [search] at h
    dsimp only at h
    split at h
    · rename_i u e
      have eq := Option.some.inj h
      exact ih S (eq ▸ e)
    · have e := List.find?_some h
      simp only [Bool.or_eq_true,eligible,decide_eq_true_eq] at e
      exact e.imp (fun t => t.2.2) (fun t => t.2.2)

theorem nextLevel {d : V → V → Prop} (oracle : Exact ci d)
    (all : ∀ S, S ∈ tests) (k : ℕ) (a b : V) :
    remains ci tests (k+1) a b ↔ remains ci tests k a b ∧
      ∀ (u v : V), ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
        ∀ S : Finset V, S.card = k → (∀ w ∈ S, remains ci tests k u w ∧ w ≠ v) →
          ∃ z, (d u z ∨ d z u) ∧ OpenWalkFrom d (↑S) u z v := by
  classical
  unfold Exact at oracle
  unfold remains
  rw [search]
  dsimp only
  cases h : search ci tests k a b with
  | some s => simp
  | none =>
    simp only [List.find?_eq_none,Bool.or_eq_true,eligible,decide_eq_true_eq,oracle,
      true_and]
    constructor
    · intro pass u v pair S card neighbors
      by_contra no
      rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact pass S (all S) (.inl ⟨card,neighbors,no⟩)
      · exact pass S (all S) (.inr ⟨card,neighbors,no⟩)
    · rintro keep S _ (⟨card,neighbors,no⟩|⟨card,neighbors,no⟩)
      · exact no (keep a b (.inl ⟨rfl,rfl⟩) S card neighbors)
      · exact no (keep b a (.inr ⟨rfl,rfl⟩) S card neighbors)

variable [Fintype V]

def skeleton (k : ℕ) (x y : V) := (search ci tests (k+1) x y).isNone

theorem recovered {d : V → V → Prop} [DecidableRel d] (oracle : Exact ci d)
    (all : ∀ S, S ∈ tests) (acyclic : ∀ v, ¬ Relation.TransGen d v v)
    (k : ℕ) (degree : ∀ a, (Finset.univ.filter (fun w => d w a)).card ≤ k)
    (x y : V) : skeleton ci tests k x y = true ↔ d x y ∨ d y x := by
  simp only [skeleton,Option.isNone_iff_eq_none]
  exact pcStableLevels d acyclic (remains ci tests) k
    (fun i j ne => by simp [remains,search,ne]) degree (nextLevel ci tests oracle all) x y

end CausalEconometrics.Discovery.Propagation
