import CausalEconometricsLean.GESClass

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {k : Graph V} {f : Graph V → ℝ}

def Invariant (f : Graph V → ℝ) :=
  ∀ ⦃a b⦄, DAG a → DAG b → Same a b → f a = f b

structure Population (g : Graph V) (f : Graph V → ℝ) : Prop where
  equiv : Invariant f
  monotone : ∀ ⦃a b i j⦄, AddEdge a b i j → f a ≤ f b
  neutral : ∀ ⦃a b i j⦄, AddEdge a b i j → (f a = f b ↔ Cut g (pa a j) i j)

theorem peel (s : Sub h k) (d : DAG k) (ne : h ≠ k) :
    ∃ a i j, Sub h a ∧ AddEdge a k i j := by
  classical
  have miss : ∃ i j, k i j ∧ ¬ h i j := by
    by_contra! no
    exact ne (funext fun i => funext fun j => propext ⟨fun p => s p,no i j⟩)
  obtain ⟨i,j,e,m⟩ := miss
  let a : Graph V := fun u v => k u v ∧ ¬ (u = i ∧ v = j)
  refine ⟨a,i,j,?_,d,fun p => p.2 ⟨rfl,rfl⟩,?_⟩
  · intro u v p
    refine ⟨s p,?_⟩
    rintro ⟨rfl,rfl⟩
    exact m p
  intro u v
  constructor
  · intro uv
    by_cases q : u = i ∧ v = j
    · exact .inr q
    · exact .inl ⟨uv,q⟩
  · rintro (⟨p,_⟩|⟨rfl,rfl⟩)
    · exact p
    · exact e

variable [Fintype V]

noncomputable def pairs (g : Graph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p => g p.1 p.2)

theorem strict (e : AddEdge h k x y) : (pairs h).card < (pairs k).card := by
  classical
  apply Finset.card_lt_card
  simp only [pairs]
  constructor
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.sub (Finset.mem_filter.mp hp).2⟩
  intro sub
  exact e.new (Finset.mem_filter.mp (sub
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (x,y),e.edge⟩))).2

theorem Population.grows (p : Population g f) (h k : Graph V) (s : Sub h k) (d : DAG k) :
    f h ≤ f k ∧ (Sub g h → f h = f k) := by
  classical
  by_cases eq : h = k
  · simp [eq]
  obtain ⟨a,i,j,l,e⟩ := peel s d eq
  obtain ⟨le,same⟩ := p.grows h a l e.prior
  exact ⟨le.trans (p.monotone e),fun m =>
    (same m).trans ((p.neutral e).mpr (isolated (m.trans l) e))⟩
termination_by (pairs k).card
decreasing_by exact strict e

/-- Compare against complete orders. Every completion of the true DAG
is neutral, and all complete orders have the same score. -/
theorem Population.maximum (p : Population g f) (dg : DAG g) (d : DAG h) : f h ≤ f g := by
  obtain ⟨r,a,ir⟩ := refineOrder d
  obtain ⟨t,b,it⟩ := refineOrder dg
  have dr : DAG (full r) := ⟨r,fun _ _ e => e⟩
  have dt : DAG (full t) := ⟨t,fun _ _ e => e⟩
  have le := (p.grows h _ (fun _ _ e => a e) dr).1
  have eq := (p.grows g _ (fun _ _ e => b e) dt).2 (fun _ _ e => e)
  exact le.trans_eq ((p.equiv dr dt (fullSame ir it)).trans eq.symm)

end CausalEconometrics.Discovery.GES
