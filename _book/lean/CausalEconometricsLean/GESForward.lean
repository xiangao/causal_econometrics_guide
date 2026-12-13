import CausalEconometricsLean.GESComposition

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}

def pa (g : Graph V) (y : V) := {i | g i y}

/-- One edge, with neither a cycle nor a duplicate. -/
structure AddEdge (g h : Graph V) (x y : V) : Prop where
  dag : DAG h
  new : ¬ g x y
  spec : ∀ i j, h i j ↔ g i j ∨ (i = x ∧ j = y)

def add (g : Graph V) (x y : V) : Graph V := fun i j => g i j ∨ (i = x ∧ j = y)

theorem addition (ord : Ordered h t) (lt : t x < t y) (no : ¬ h x y) :
    AddEdge h (add h x y) x y := by
  refine ⟨⟨t,?_⟩,no,fun _ _ => Iff.rfl⟩
  rintro i j (e|⟨rfl,rfl⟩)
  · exact ord e
  exact lt

theorem extend {P : Set V} (b : V) (U : Finset V) (h : ∀ i ∈ U, Cut g P i b) :
    ∀ S : Finset V, S ⊆ U → ∀ i ∈ U, i ∉ S → Cut g (↑S ∪ P) i b := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert a S ha ih =>
    intro sub i iu no
    have m := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)
    have left := m i iu (fun q => no (Finset.mem_insert_of_mem q))
    have right := m a (sub (Finset.mem_insert_self _ _)) ha
    rw [Finset.coe_insert,Set.insert_union]
    exact compose left right

variable [Fintype V]

/-- Forward termination in one representative is enough. Composition
extends the separate null tests to the ordered pairwise constraints. -/
theorem forwardFits (ord : Ordered h t) (inj : Function.Injective t)
    (stop : ∀ i j k, AddEdge h k i j → Cut g (pa h j) i j) :
    Fits g h t Finset.univ := by
  classical
  intro b _ x lt no
  let U := Finset.univ.filter (fun i => t i < t b ∧ ¬ h i b)
  have hU (i : V) : i ∈ U ↔ t i < t b ∧ ¬ h i b := by simp [U]
  have all (i : V) (hi : i ∈ U) : Cut g (pa h b) i b := by
    obtain ⟨e,n⟩ := (hU i).mp hi
    exact stop _ _ _ (addition ord e n)
  have eq : (↑(U.erase x) : Set V) ∪ pa h b = rest t x b := by
    ext u
    simp only [Set.mem_union,Finset.mem_coe,Finset.mem_erase,hU,pa,rest,Set.mem_setOf_eq]
    constructor
    · rintro (⟨ne,l,_⟩|e)
      · exact ⟨l.le,ne,fun eq => l.ne (congrArg t eq)⟩
      · exact ⟨(ord e).le,fun eq => no (eq ▸ e),fun eq => (ord e).ne (congrArg t eq)⟩
    rintro ⟨l,ne,diff⟩
    by_cases p : h u b
    · exact .inr p
    exact .inl ⟨ne,lt_of_le_of_ne l (fun e => diff (inj e)),p⟩
  rw [← eq]
  exact extend b U all _ (Finset.erase_subset _ _) _ ((hU _).mpr ⟨lt,no⟩)
    (by simp)

end CausalEconometrics.Discovery.GES
