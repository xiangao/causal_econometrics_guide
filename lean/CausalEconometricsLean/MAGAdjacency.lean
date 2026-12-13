import CausalEconometricsLean.MAGCut

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}

/-- A projected link is a chain of parent-child families in the ancestors
of the pair. Consecutive families must meet at a hidden vertex. -/
def Link (g : Graph V) (O : Set V) (x y : V) :=
  ∃ a b, family g a x ∧ family g b y ∧ Joined g (pair g x y) O a b

def Legal (O : Set V) (x y : V) (S : Set V) :=
  S ⊆ O ∧ x ∉ S ∧ y ∉ S

def canonical (g : Graph V) (O : Set V) (x y : V) :=
  {i | i ∈ O ∧ i ∈ pair g x y ∧ i ≠ x ∧ i ≠ y}

theorem canonicalLegal : Legal O x y (canonical g O x y) :=
  ⟨fun _ h => h.1,fun h => h.2.2.1 rfl,fun h => h.2.2.2 rfl⟩

theorem Link.symm (p : Link g O x y) : Link g O y x := by
  obtain ⟨i,j,l,r,q⟩ := p
  exact ⟨j,i,r,l,q.symm.enlarge (fun _ h => Or.symm h) (pairClosed _ _ _)⟩

theorem Link.connected (p : Link g O x y) (s : Legal O x y S) : ¬ Cut g S x y := by
  rintro ⟨U,L,cl,hx,hy,sub,l,r,uni⟩
  obtain ⟨a,b,fa,fb,path⟩ := p
  have z := path.weaken (pairSub cl hx hy) (fun _ _ n h => n (s.1 h)) (pairClosed _ _ _)
  exact r ((uniformColor uni z.right fb s.2.2).mp
    ((z.same uni).mp ⟨x,fa,s.2.1,l⟩))

/-- If the two endpoints can be separated at all, conditioning on their
other observed ancestors suffices. The proof colors only families reachable
from some family of x by hidden intersections. -/
theorem splitCanonical (no : ¬ Link g O x y) :
    Cut g (canonical g O x y) x y := by
  let U := pair g x y
  let R := fun b => ∃ a, family g a x ∧ Joined g U O a b
  let L := fun i => i = x ∨ (i ∉ O ∧ R i)
  have cl : Closed g U := pairClosed _ _ _
  have paint {v i} (hv : v ∈ U) (f : family g v i) (n : i ∉ canonical g O x y) :
      L i ↔ R v := by
    have hi := cl.ancestor (famAnc f) hv
    by_cases ix : i = x
    · subst i
      exact iff_of_true (.inl rfl) ⟨v,f,.refl hv⟩
    by_cases io : i ∈ O
    · have iy : i = y := by
        by_contra ne
        exact n ⟨io,hi,ix,ne⟩
      subst i
      exact iff_of_false (fun h => (h.resolve_left ix).1 io)
        (fun ⟨a,l,p⟩ => no ⟨a,v,l,f,p⟩)
    have step := Joined.step hi hv io (.inl rfl) f
    constructor
    · intro h
      obtain ⟨a,l,p⟩ := (h.resolve_left ix).2
      exact ⟨a,l,p.trans step⟩
    rintro ⟨a,l,p⟩
    exact .inr ⟨io,a,l,p.trans step.symm⟩
  have hx : x ∈ U := Or.inl ReflTransGen.refl
  have hy : y ∈ U := Or.inr ReflTransGen.refl
  refine ⟨U,L,cl,hx,hy,fun _ h => h.2.1,.inl rfl,?_,?_⟩
  · intro h
    obtain ⟨a,l,p⟩ := (paint hy (.inl rfl) canonicalLegal.2.2).mp h
    exact no ⟨a,y,l,.inl rfl,p⟩
  intro v hv i j l r m n
  exact (paint hv l m).trans (paint hv r n).symm

theorem noSeparator :
    Link g O x y ↔ ∀ S, Legal O x y S → ¬ Cut g S x y :=
  ⟨fun p _ s => p.connected s,fun h => by
    by_contra no
    exact h _ canonicalLegal (splitCanonical no)⟩

end CausalEconometrics.LatentDiscovery.Projection
