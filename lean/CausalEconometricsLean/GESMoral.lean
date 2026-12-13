import CausalEconometricsLean.Discovery

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

abbrev Graph (V : Type*) := V → V → Prop

def Ordered (g : Graph V) (r : V → ℕ) := ∀ ⦃a b⦄, g a b → r a < r b

def DAG (g : Graph V) := ∃ r, Ordered g r

def Closed (g : Graph V) (U : Set V) := ∀ ⦃a b⦄, g a b → b ∈ U → a ∈ U

def family (g : Graph V) (b a : V) := a = b ∨ g a b

/-- Moral separation. Enlarge the queried vertices to any set closed
under parents. After removing the conditioning set, the two colors
must be constant on every surviving part of a child-parent family. -/
def Cut (g : Graph V) (S : Set V) (x y : V) :=
  ∃ (U : Set V) (L : V → Prop), Closed g U ∧ x ∈ U ∧ y ∈ U ∧ S ⊆ U ∧
    L x ∧ ¬ L y ∧ ∀ ⦃b⦄, b ∈ U → ∀ ⦃i j⦄,
      family g b i → family g b j → i ∉ S → j ∉ S → (L i ↔ L j)

def pre (t : V → ℕ) (b : V) := {u | t u ≤ t b}

def rest (t : V → ℕ) (x b : V) := {u | t u ≤ t b ∧ u ≠ x ∧ u ≠ b}

/-- Ordered pairwise Markov statements required by h on the active
prefix W. For each earlier nonparent condition on all other predecessors. -/
def Fits (g h : Graph V) (t : V → ℕ) (W : Finset V) :=
  ∀ ⦃b⦄, b ∈ W → ∀ ⦃x⦄, t x < t b → ¬ h x b → Cut g (rest t x b) x b

variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {U : Set V} {W : Finset V}

theorem Ordered.noLoop (a : Ordered g r) (v : V) : ¬ g v v := fun e => (a e).false

theorem Ordered.le (a : Ordered g r) (p : Relation.ReflTransGen g x y) : r x ≤ r y := by
  induction p with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans (a e).le

theorem Closed.ancestor (c : Closed g U) (p : Relation.ReflTransGen g x y) (hy : y ∈ U) :
    x ∈ U := by
  induction p with
  | refl => exact hy
  | tail _ e ih => exact ih (c e hy)

theorem contain (hx : x ∈ U) (hy : y ∈ U) (hs : rest t x y ⊆ U) :
    pre t y ⊆ U := by
  intro u hu
  by_cases ux : u = x
  · exact ux.symm ▸ hx
  by_cases uy : u = y
  · exact uy.symm ▸ hy
  exact hs ⟨hu,ux,uy⟩

/-- A missing predecessor cannot share a family with the last vertex. -/
theorem parentAtEnd (fit : Fits g h t W) (hy : y ∈ W) (lt : t x < t y)
    (hz : t z ≤ t y) (a : family g z x) (b : family g z y) : h x y := by
  by_contra no
  obtain ⟨U,L,_,hx,ey,sub,pos,neg,eq⟩ := fit hy lt no
  have inc := contain hx ey sub
  exact neg ((eq (inc (show z ∈ pre t y from hz)) a b
    (fun q => q.2.1 rfl) (fun q => q.2.2 rfl)).mp pos)

end CausalEconometrics.Discovery.GES
