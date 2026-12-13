import CausalEconometricsLean.GESMoral

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

def pad (g : Graph V) (y z : V) : Graph V :=
  fun i j => g i j ∨ (j = z ∧ g i y) ∨ (j = y ∧ i ≠ y ∧ g i z)

def flip (g : Graph V) (y z : V) : Graph V :=
  fun i j => (g i j ∧ ¬ (i = y ∧ j = z)) ∨ (i = z ∧ j = y)

def turn (g : Graph V) (y z : V) := flip (pad g y z) y z

def Covered (g : Graph V) (y z : V) :=
  g y z ∧ ∀ u, u ≠ y → (g u z ↔ g u y)

/-- Every extension in the first constructor can be split into single
edge insertions. The second constructor is a single covered reversal. -/
inductive Move : Graph V → Graph V → Prop
  | grow {g k} (sub : ∀ ⦃u v⦄, g u v → k u v) (dag : DAG k) : Move g k
  | reverse {g y z} (dag : DAG g) (e : Covered g y z) : Move g (flip g y z)

variable {g h : Graph V} {x y z : V} {t r : V → ℕ}

theorem flipped (dag : DAG g) (cov : Covered g y z) : DAG (flip g y z) := by
  classical
  obtain ⟨r,ord⟩ := dag
  obtain ⟨s,h⟩ := (coveredReversalGraph g r (fun _ _ h => ord h) y z cov.1 cov.2).1
  exact ⟨s,fun _ _ e => h _ _ e⟩

theorem padded (e : g y z) : Covered (pad g y z) y z := by
  refine ⟨Or.inl e,?_⟩
  intro u ne
  simp only [pad,ne_eq,ne,not_false_eq_true,true_and]
  tauto

theorem pivotMoves (e : g y z) (dag : DAG (pad g y z)) :
    Relation.ReflTransGen Move g (turn g y z) :=
  (Relation.ReflTransGen.single (.grow (fun _ _ a => .inl a) dag)).tail (.reverse dag (padded e))

theorem turnedFamily {u v : V} (h : family (turn g y z) v u) :
    family g v u ∨ (v = y ∨ v = z) ∧ (family g y u ∨ family g z u) := by
  rcases h with rfl|⟨old|⟨rfl,a⟩|⟨rfl,_,a⟩,_⟩|⟨rfl,rfl⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr old)
  · exact .inr ⟨.inr rfl,.inl (.inr a)⟩
  · exact .inr ⟨.inl rfl,.inr (.inr a)⟩
  · exact .inr ⟨.inl rfl,.inr (.inl rfl)⟩

theorem other {u v : V} (ny : v ≠ y) (nz : v ≠ z) :
    turn g y z u v ↔ g u v := by
  simp [turn,flip,pad,ny,nz]

theorem fewer (ord : Ordered g r) (e : g y z) (h : turn g y z y x) :
    g y x ∧ x ≠ z := by
  have ne : y ≠ z := fun eq => (ord e).ne (congrArg r eq)
  have no := ord.noLoop y
  simpa [turn,flip,pad,ne,no] using h

end CausalEconometrics.Discovery.GES
