import CausalEconometricsLean.MAGPrune

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {O S : Set V} {a b c d i j k x y u v w : V}
variable {m n : Mixed V} {T : V → V → Set V → Prop}

/-- Ancestral graph without selection variables. The first argument of
tip is the marked end. The path relation is reflexive. -/
structure Ancestral (m : Mixed V) : Prop where
  anti : ∀ ⦃i j⦄, Anc m.arrow i j → Anc m.arrow j i → i = j
  marks : ∀ i j, m.tip i j ↔ m.edge i j ∧ ¬ Anc m.arrow i j

structure Fits (O : Set V) (T : V → V → Set V → Prop) (m : Mixed V) : Prop where
  max : Maximal m O
  anc : Ancestral m
  law : ∀ ⦃i j S⦄, i ∈ O → j ∈ O → i ≠ j → Legal O i j S →
    (Separated m O S i j ↔ T i j S)

theorem faithfulProjection {g : Graph V} (dag : DAG g) :
    Fits O (fun i j S => Cut g S i j) (project g O) := by
  refine ⟨projected dag,⟨?_,?_⟩,fun _ _ _ oi oj _ ok => projection dag oi oj ok⟩
  · obtain ⟨r,o⟩ := dag
    exact fun _ _ p q => noBack o (arrowAncestor p) (arrowAncestor q)
  intro i j
  constructor
  · rintro ⟨oi,oj,ne,l,p⟩
    exact ⟨⟨oi,oj,ne,l⟩,mt arrowAncestor p⟩
  rintro ⟨e,p⟩
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,mt (projectAnc e.1 e.2.1) p⟩

theorem Fits.adj (f : Fits O T m) (h : Fits O T n) (e : m.edge i j) : n.edge i j := by
  obtain ⟨l,r,ne⟩ := f.max.ends e
  by_contra no
  obtain ⟨W,ok,sep⟩ := h.max.split l r ne no
  exact adjacentConnected e ok ((f.law l r ne ok).mpr ((h.law l r ne ok).mp sep))

theorem Fits.head (f : Fits O T m) (e : m.arrow i j) : m.tip j i := by
  refine (f.anc.marks j i).mpr ⟨f.max.sym e.1,?_⟩
  exact fun p => (f.max.ends e.1).2.2 (f.anc.anti (.single e) p)

theorem Fits.forward (f : Fits O T m) (e : m.edge i j) (p : Anc m.arrow i j) :
    m.arrow i j := ⟨e,fun z => ((f.anc.marks i j).mp z).2 p⟩

theorem Fits.edge (f : Fits O T m) (p : m.tip i j) : m.edge i j :=
  ((f.anc.marks i j).mp p).1

theorem Fits.block (f : Fits O T m) (p : m.tip i j) : ¬ Anc m.arrow i j :=
  ((f.anc.marks i j).mp p).2

/-- The mark at i must hold throughout the class. -/
def Head (O : Set V) (T : V → V → Set V → Prop) (i j : V) :=
  ∀ ⦃m⦄, Fits O T m → m.tip i j

def Tail (O : Set V) (T : V → V → Set V → Prop) (i j : V) :=
  ∀ ⦃m⦄, Fits O T m → m.arrow i j

def Circle (O : Set V) (T : V → V → Set V → Prop) (i j : V) :=
  (∃ m, Fits O T m ∧ m.tip i j) ∧ ∃ n, Fits O T n ∧ n.arrow i j

theorem ambiguity (f : Fits O T m) (e : m.edge i j) :
    Circle O T i j ↔ ¬ Head O T i j ∧ ¬ Tail O T i j := by
  constructor
  · rintro ⟨⟨_,l,h⟩,⟨_,r,t⟩⟩
    exact ⟨fun a => t.2 (a r),fun a => (a l).2 h⟩
  rintro ⟨h,t⟩
  unfold Head at h
  unfold Tail at t
  push_neg at h t
  obtain ⟨u,hu,nu⟩ := h
  obtain ⟨v,hv,nv⟩ := t
  refine ⟨⟨v,hv,?_⟩,u,hu,f.adj hu e,nu⟩
  by_contra no
  exact nv ⟨f.adj hv e,no⟩

end CausalEconometrics.LatentDiscovery.PAG
