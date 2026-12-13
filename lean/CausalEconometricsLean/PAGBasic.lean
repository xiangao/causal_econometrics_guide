import CausalEconometricsLean.PAGClass

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {O S : Set V} {a b c d i j k x y u v w : V}
variable {m n : Mixed V} {T : V → V → Set V → Prop}

/-- Only the skeleton and one separating set for each nonedge are
needed for the initial triple decisions. -/
def Noncollider (O : Set V) (T : V → V → Set V → Prop) (a b c : V) :=
  ∀ ⦃m⦄, Fits O T m → ¬ colliderAt m a b c

theorem initial (f : Fits O T m) (ab : m.edge a b) (bc : m.edge b c)
    (ne : a ≠ c) (ok : Legal O a c S) (sep : T a c S) :
    colliderAt m a b c ↔ b ∉ S :=
  triple f.max ab bc ok ((f.law (f.max.ends ab).1 (f.max.ends bc).2.1 ne ok).mpr sep)

theorem r0 (f : Fits O T m) (ab : m.edge a b) (bc : m.edge b c)
    (ne : a ≠ c) (ok : Legal O a c S) (sep : T a c S) (out : b ∉ S) :
    Head O T b a ∧ Head O T b c := by
  have all : ∀ ⦃n⦄, Fits O T n → colliderAt n a b c :=
    fun _ h => (initial h (f.adj h ab) (f.adj h bc) ne ok sep).mpr out
  exact ⟨fun _ h => (all h).1,fun _ h => (all h).2⟩

theorem unshielded (f : Fits O T m) (ab : m.edge a b) (bc : m.edge b c)
    (ne : a ≠ c) (gap : ¬ m.edge a c) :
    (Head O T b a ∧ Head O T b c) ∨ Noncollider O T a b c := by
  obtain ⟨W,ok,p⟩ := f.max.split (f.max.ends ab).1 (f.max.ends bc).2.1 ne gap
  have sep := (f.law (f.max.ends ab).1 (f.max.ends bc).2.1 ne ok).mp p
  by_cases h : b ∈ W
  · exact .inr fun _ g col => (initial g (f.adj g ab) (f.adj g bc) ne ok sep).mp col h
  exact .inl (r0 f ab bc ne ok sep h)

theorem r1 (f : Fits O T m) (bc : m.edge b c) (head : Head O T b a)
    (nc : Noncollider O T a b c) : Tail O T b c ∧ Head O T c b := by
  have tail : Tail O T b c := fun _ h => ⟨f.adj h bc,fun p => nc h ⟨head h,p⟩⟩
  exact ⟨tail,fun _ h => h.head (tail h)⟩

theorem r2 (f : Fits O T m) (ac : m.edge a c)
    (chain : Tail O T a b ∧ Head O T c b ∨ Head O T b a ∧ Tail O T b c) :
    Head O T c a := by
  intro n h
  refine (h.anc.marks _ _).mpr ⟨h.max.sym (f.adj h ac),?_⟩
  intro p
  rcases chain with ⟨t,l⟩|⟨l,t⟩
  · exact h.block (l h) (p.tail (t h))
  exact h.block (l h) (p.head (t h))

theorem r3 (f : Fits O T m) (ad : m.edge a d) (cd : m.edge c d) (bd : m.edge b d)
    (ha : Head O T b a) (hc : Head O T b c) (nc : Noncollider O T a d c) :
    Head O T b d := by
  intro n h
  refine (h.anc.marks _ _).mpr ⟨f.adj h bd,?_⟩
  intro p
  apply nc h
  constructor
  · by_contra no
    exact h.block (ha h) (p.tail ⟨h.max.sym (f.adj h ad),no⟩)
  by_contra no
  exact h.block (hc h) (p.tail ⟨h.max.sym (f.adj h cd),no⟩)

end CausalEconometrics.LatentDiscovery.PAG
