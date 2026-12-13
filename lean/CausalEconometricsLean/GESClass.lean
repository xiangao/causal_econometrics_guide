import CausalEconometricsLean.GESForward

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {k : Graph V}

def adj (g : Graph V) (i j : V) := g i j ∨ g j i
def trip (g : Graph V) (i j l : V) := i ≠ l ∧ g i j ∧ g l j ∧ ¬ adj g i l

structure Same (g h : Graph V) : Prop where
  skel : ∀ i j, adj g i j ↔ adj h i j
  marks : ∀ i j l, trip g i j l ↔ trip h i j l

theorem Same.refl (g : Graph V) : Same g g := ⟨fun _ _ => .rfl,fun _ _ _ => .rfl⟩

theorem Same.trans (a : Same g h) (b : Same h k) : Same g k :=
  ⟨fun i j => (a.skel i j).trans (b.skel i j),
    fun i j l => (a.marks i j l).trans (b.marks i j l)⟩

theorem Same.symm (a : Same g h) : Same h g :=
  ⟨fun i j => (a.skel i j).symm,fun i j l => (a.marks i j l).symm⟩

theorem reverseSame (dag : DAG g) (cov : Covered g x y) : Same g (flip g x y) := by
  classical
  obtain ⟨r,ord⟩ := dag
  obtain ⟨_,a,b⟩ := coveredReversalGraph g r (fun _ _ e => ord e) x y cov.1 cov.2
  exact ⟨fun i j => (a i j).symm,fun i j l => (b i j l).symm⟩

def full (r : V → ℕ) : Graph V := fun i j => r i < r j

theorem fullSame (ir : Function.Injective r) (it : Function.Injective t) :
    Same (full r) (full t) := by
  have a {s : V → ℕ} (h : Function.Injective s) (i j : V) :
      adj (full s) i j ↔ i ≠ j := by
    unfold adj full
    rw [← ne_iff_lt_or_gt,h.ne_iff]
  have b {s : V → ℕ} (h : Function.Injective s) (i j l : V) :
      ¬ trip (full s) i j l := fun p => p.2.2.2 ((a h i l).mpr p.1)
  exact ⟨fun i j => (a ir i j).trans (a it i j).symm,
    fun i j l => iff_of_false (b ir i j l) (b it i j l)⟩

def Sub (g h : Graph V) := ∀ ⦃i j⦄, g i j → h i j

theorem Sub.trans (a : Sub g h) (b : Sub h k) : Sub g k := fun _ _ e => b (a e)

theorem Sub.dag (a : Sub g h) (d : DAG h) : DAG g := by
  obtain ⟨s,o⟩ := d
  exact ⟨s,fun _ _ e => o (a e)⟩

theorem AddEdge.sub (a : AddEdge g h x y) : Sub g h :=
  fun i j e => (a.spec i j).mpr (.inl e)

theorem AddEdge.edge (a : AddEdge g h x y) : h x y := (a.spec x y).mpr (.inr ⟨rfl,rfl⟩)

theorem AddEdge.prior (a : AddEdge g h x y) : DAG g := a.sub.dag a.dag

/-- With the true parents already included, adding an earlier variable
does not improve the population likelihood. -/
theorem isolated (a : Sub g h) (e : AddEdge h k x y) : Cut g (pa h y) x y := by
  obtain ⟨s,o⟩ := e.dag
  have hs {i j} (p : g i j) := o (e.sub (a p))
  refine ⟨pre s y,fun i => i ≠ y,fun _ _ p l => (hs p).le.trans l,(o e.edge).le,le_refl (s y),
    fun _ p => (o (e.sub p)).le,fun eq => (o e.edge).ne (congrArg s eq),not_not.mpr rfl,?_⟩
  intro v hv i j fi fj ni nj
  have eq {u} (f : family g v u) (n : u ∉ pa h y) : u = y ↔ v = y := by
    rcases f with rfl|p
    · exact Iff.rfl
    exact iff_of_false (fun uy => (not_lt_of_ge (show s v ≤ s y from hv)) (uy ▸ hs p))
      (fun vy => n (vy ▸ a p))
  exact not_congr ((eq fi ni).trans (eq fj nj).symm)

end CausalEconometrics.Discovery.GES
