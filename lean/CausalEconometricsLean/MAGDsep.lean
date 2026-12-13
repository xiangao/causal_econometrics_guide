import CausalEconometricsLean.MAGPath

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {m : Mixed V} {L : V → Prop}

/-- Maximality and symmetry suffice for the separator construction. -/
structure Maximal (m : Mixed V) (O : Set V) : Prop where
  sym : ∀ ⦃i j⦄, m.edge i j → m.edge j i
  ends : ∀ ⦃i j⦄, m.edge i j → i ∈ O ∧ j ∈ O ∧ i ≠ j
  split : ∀ ⦃i j⦄, i ∈ O → j ∈ O → i ≠ j → ¬ m.edge i j →
    ∃ S, Legal O i j S ∧ Separated m O S i j

theorem projected (dag : DAG g) : Maximal (project g O) O :=
  ⟨fun _ _ e => symmetric e,fun _ _ e => ⟨e.1,e.2.1,e.2.2.1⟩,
    fun _ _ oi oj ne => (maximal dag oi oj ne).mp⟩

theorem adjacentConnected (e : m.edge x y) (ok : Legal O x y S) :
    ¬ Separated m O S x y := by
  rintro ⟨A,L,_,_,l,r,_,pos,neg,pa⟩
  exact neg ((pa l r e (.inl ok.2.1) (.inl ok.2.2)).mp pos)

theorem Maximal.paint (h : Maximal m O) (ax : x ∈ A) :
    Paint m A (dsepSet m A x) (reachedHead m A x) := by
  intro i j ai aj e l r
  have ne := (h.ends e).2.2
  exact ⟨go ax ai aj e ne l r,go ax aj ai (h.sym e) ne.symm r l⟩

theorem Maximal.ancestral (h : Maximal m O) (ox : x ∈ O) (oy : y ∈ O) :
    pair m.arrow x y ⊆ O := by
  have cl : Closed m.arrow O := fun _ _ e _ => (h.ends e.1).1
  exact pairSub cl ox oy

def Dsep (m : Mixed V) (x y : V) := dsepSet m (pair m.arrow x y) x

theorem Maximal.notReached (h : Maximal m O) (ox : x ∈ O) (oy : y ∈ O)
    (ne : x ≠ y) (missing : ¬ m.edge x y) : y ∉ Dsep m x y := by
  rintro ⟨U,j,p⟩
  obtain ⟨S,s,W,L,_,cl,l,r,_,pos,neg,pa⟩ := h.split ox oy ne missing
  exact neg ((p.same pa (pairSub cl l r) s.2.1 (.inl s.2.2)).mp pos)

/-- D-SEP is the set of collider neighbors of x in the ancestors
of x and y. For nonadjacent endpoints this set separates them. -/
theorem Maximal.separator (h : Maximal m O) (ox : x ∈ O) (oy : y ∈ O)
    (ne : x ≠ y) (missing : ¬ m.edge x y) :
    Legal O x y (Dsep m x y) ∧ Separated m O (Dsep m x y) x y := by
  let A := pair m.arrow x y
  have sub := h.ancestral ox oy
  have l : x ∈ A := Or.inl ReflTransGen.refl
  have r : y ∈ A := Or.inr ReflTransGen.refl
  have incl : Dsep m x y ⊆ A := fun _ ⟨_,_,p⟩ => p.last.1
  have ny := h.notReached ox oy ne missing
  refine ⟨⟨incl.trans sub,fun ⟨_,_,p⟩ => p.startNe rfl,ny⟩,A,_,sub,pairClosed _ _ _,
    l,r,incl,.inl rfl,?_,h.paint l⟩
  rintro (eq|⟨U,i,p,_⟩)
  · exact ne eq
  exact ny ⟨U,i,p⟩

end CausalEconometrics.LatentDiscovery.Projection
