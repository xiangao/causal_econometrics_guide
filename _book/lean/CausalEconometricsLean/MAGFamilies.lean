import CausalEconometricsLean.GESMoral

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

/-- Ancestors include the vertex itself. O denotes the observed vertices. -/
abbrev Anc (g : Graph V) := ReflTransGen g

def above (g : Graph V) (A : Set V) := {v | ∃ u ∈ A, Anc g v u}

def pair (g : Graph V) (a b : V) := {i | Anc g i a ∨ Anc g i b}

/-- A node here indexes its family (itself and its parents). Connect two
families when they share a vertex outside the deleted set. -/
def overlap (g : Graph V) (U S : Set V) (a b : V) :=
  a ∈ U ∧ b ∈ U ∧ ∃ i, i ∉ S ∧ family g a i ∧ family g b i

structure Joined (g : Graph V) (U S : Set V) (a b : V) : Prop where
  left : a ∈ U
  right : b ∈ U
  path : ReflTransGen (overlap g U S) a b

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}

theorem aboveClosed (g : Graph V) (A : Set V) : Closed g (above g A) := by
  rintro i j e ⟨k,h,p⟩
  exact ⟨k,h,p.head e⟩

theorem selfAbove (g : Graph V) (h : a ∈ A) : a ∈ above g A := ⟨a,h,.refl⟩

theorem pairClosed (g : Graph V) (a b : V) : Closed g (pair g a b) := by
  intro i j e h
  exact Or.imp (fun p => p.head e) (fun p => p.head e) h

theorem pairSub (cl : Closed g U) (l : a ∈ U) (r : b ∈ U) : pair g a b ⊆ U := by
  intro i h
  exact Or.elim h (fun p => cl.ancestor p l) (fun p => cl.ancestor p r)

theorem famAnc (h : family g b a) : Anc g a b :=
  h.elim (fun e => e ▸ ReflTransGen.refl) ReflTransGen.single

theorem Joined.symm (p : Joined g U S a b) : Joined g U S b a := by
  refine ⟨p.right,p.left,ReflTransGen.symmetric ?_ p.path⟩
  rintro u v ⟨hu,hv,i,n,p,q⟩
  exact ⟨hv,hu,i,n,q,p⟩

theorem Joined.refl (h : a ∈ U) : Joined g U S a a := ⟨h,h,.refl⟩

theorem Joined.trans (p : Joined g U S a b) (q : Joined g U S b c) :
    Joined g U S a c := ⟨p.left,q.right,p.path.trans q.path⟩

theorem Joined.step (ha : a ∈ U) (hb : b ∈ U) (n : i ∉ S)
    (l : family g a i) (r : family g b i) :
    Joined g U S a b := ⟨ha,hb,.single ⟨ha,hb,i,n,l,r⟩⟩

theorem Joined.weaken (p : Joined g U S a b) (more : U ⊆ W)
    (less : ∀ i ∈ U, i ∉ S → i ∉ A) (cl : Closed g U) :
    Joined g W A a b := by
  refine ⟨more p.left,more p.right,?_⟩
  apply ReflTransGen.lift (fun i => i) _ p.path
  rintro u v ⟨hu,hv,i,n,l,r⟩
  exact ⟨more hu,more hv,i,less i (cl.ancestor (famAnc l) hu) n,l,r⟩

theorem Joined.enlarge (p : Joined g U S a b) (more : U ⊆ W) (cl : Closed g U) :
    Joined g W S a b := p.weaken more (fun _ _ n => n) cl

end CausalEconometrics.LatentDiscovery.Projection
