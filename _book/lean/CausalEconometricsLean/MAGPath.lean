import CausalEconometricsLean.MAGProjection

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {m : Mixed V} {L : V → Prop}

/-- A simple path from x whose internal vertices are colliders. The
set before the last edge contains all visited vertices except its target. -/
inductive Collider (m : Mixed V) (A : Set V) (x : V) : Set V → V → V → Prop where
  | first {i} : x ∈ A → i ∈ A → m.edge x i → x ≠ i → Collider m A x {x} x i
  | next {U i j k} : Collider m A x U i j → m.tip j i → m.tip j k →
      k ∈ A → m.edge j k → j ≠ k → k ∉ U → Collider m A x (insert j U) j k

def Reaches (m : Mixed V) (A : Set V) (x i : V) := ∃ U j, Collider m A x U j i

def Enters (m : Mixed V) (A : Set V) (x i : V) :=
  ∃ U j, Collider m A x U j i ∧ m.tip i j

theorem Collider.last (p : Collider m A x U i j) :
    j ∈ A ∧ m.edge i j ∧ j ∉ U ∧ x ∈ U := by
  induction p with
  | first _ h e ne =>
    exact ⟨h,e,fun q => ne (Eq.symm q),rfl⟩
  | next _ _ _ h e ne fresh ih =>
    exact ⟨h,e,fun q => q.elim (Ne.symm ne) fresh,.inr ih.2.2.2⟩

theorem Collider.prior (p : Collider m A x U i j) (inPath : k ∈ U) (ne : x ≠ k) :
    Enters m A x k := by
  induction p with
  | first => exact (ne (Eq.symm inPath)).elim
  | next path head _ _ _ _ _ ih =>
    rcases inPath with rfl|earlier
    · exact ⟨_,_,path,head⟩
    exact ih earlier

theorem Collider.startNe (p : Collider m A x U i j) : x ≠ j :=
  fun e => p.last.2.2.1 (e ▸ p.last.2.2.2)

theorem Collider.same (p : Collider m A x U i j) (pa : Paint m W S L) (sub : A ⊆ W)
    (nx : x ∉ S) (ok : j ∉ S ∨ m.tip j i) : L x ↔ L j := by
  induction p with
  | first l r e _ => exact pa (sub l) (sub r) e (.inl nx) ok
  | next path head tip r e _ _ ih =>
    exact (ih (.inr head)).trans (pa (sub path.last.1) (sub r) e (.inr tip) ok)

def dsepSet (m : Mixed V) (A : Set V) (x : V) := {i | Reaches m A x i}

def reachedHead (m : Mixed V) (A : Set V) (x i : V) := x = i ∨ Enters m A x i

/-- Extending a collider path to a visited vertex uses its earlier prefix. -/
theorem go (ax : x ∈ A) (ai : i ∈ A) (aj : j ∈ A) (e : m.edge i j) (ne : i ≠ j)
    (l : i ∉ dsepSet m A x ∨ m.tip i j) (r : j ∉ dsepSet m A x ∨ m.tip j i)
    (pos : reachedHead m A x i) : reachedHead m A x j := by
  by_cases eq : x = j
  · exact .inl eq
  right
  have done {U} (p : Collider m A x U i j) : Enters m A x j :=
    ⟨U,i,p,r.resolve_left (fun h => h ⟨U,i,p⟩)⟩
  rcases pos with rfl|⟨U,b,p,h⟩
  · exact done (.first ax aj e ne)
  by_cases old : j ∈ U
  · exact p.prior old eq
  exact done (.next p h (l.resolve_left (fun no => no ⟨U,b,p⟩)) aj e ne old)

end CausalEconometrics.LatentDiscovery.Projection
