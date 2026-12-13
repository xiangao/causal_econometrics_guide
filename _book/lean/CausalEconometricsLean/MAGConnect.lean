import CausalEconometricsLean.MAGRoute

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {p q t : V × V} {n : ℕ}

theorem anchorLeft (h : Joined g {k | Anc g k a} O b a) :
    Joined g (pair g a i) O a b := by
  have cl : Closed g {k | Anc g k a} := fun _ _ e p => ReflTransGen.head e p
  exact h.symm.enlarge (fun _ p => Or.inl p) cl

theorem anchorRight (h : Joined g {k | Anc g k a} O b a) :
    Joined g (pair g i a) O b a := by
  have cl : Closed g {k | Anc g k a} := fun _ _ e p => ReflTransGen.head e p
  exact h.enlarge (fun _ p => Or.inr p) cl

theorem anchors (p : Joined g {k | Anc g k a} O i a)
    (q : Joined g {k | Anc g k b} O j b) (e : overlap g U O i j) :
    Span g O (a,a) (b,b) := by
  obtain ⟨_,_,u,hidden,f,h⟩ := e
  have l := anchorLeft (i := b) p
  have r := anchorRight (i := a) q
  exact (l.trans (.step l.right r.left hidden f h)).trans r

theorem toAnchor (sub : A ⊆ O) (cl : Closed (project g O).arrow A)
    (ha : a ∈ above g A) (p : ReflTransGen (overlap g (above g A) O) a b) (x : V) :
    ∃ v ∈ A, Joined g {k | Anc g k v} O b v ∧ ∃ n, Route g O A n (x,a) (v,v) := by
  induction p with
  | refl =>
    obtain ⟨v,hv,path⟩ := anchor sub cl ha
    exact ⟨v,hv,path,0,.one (anchorRight path)⟩
  | tail _ e ih =>
    obtain ⟨u,hu,path,n,old⟩ := ih
    obtain ⟨v,hv,next⟩ := anchor sub cl e.2.1
    exact ⟨v,hv,next,n+1,old.append hu (anchors path next e)⟩

theorem connect (sub : A ⊆ O) (cl : Closed (project g O).arrow A)
    (path : Joined g (above g A) O a b) (x y : V) :
    ∃ n, Route g O A n (x,a) (y,b) := by
  obtain ⟨v,hv,h,n,r⟩ := toAnchor sub cl path.left path.path x
  exact ⟨n+1,r.append hv (anchorLeft h)⟩

end CausalEconometrics.LatentDiscovery.Projection
