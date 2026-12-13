import CausalEconometricsLean.PAGDiscriminate

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {O S : Set V} {a b c d i j k x y u v w : V}
variable {m n : Mixed V} {T : V → V → Set V → Prop}

def Edge (O : Set V) (T : V → V → Set V → Prop) (a b : V) :=
  ∀ ⦃n⦄, Fits O T n → n.edge a b

theorem common (f : Fits O T m) (e : m.edge i j) : Edge O T i j :=
  fun _ h => f.adj h e

/-- An uncovered potentially directed path after the initial collider
decisions has a noncollider at each interior vertex. Only these facts
are required. We retain the first and last edges. -/
inductive Path (O : Set V) (T : V → V → Set V → Prop) (a u : V) : V → V → Prop where
  | one : Edge O T a u → Path O T a u a u
  | more {v b c} : Path O T a u v b → Edge O T b c →
      Noncollider O T v b c → Path O T a u b c

theorem Path.ends (p : Path O T a u v b) : Edge O T a u ∧ Edge O T v b := by
  induction p with
  | one e => exact ⟨e,e⟩
  | more _ e _ h => exact ⟨h.1,e⟩

theorem Path.forward (p : Path O T a u v b) (h : Fits O T m) (first : m.arrow a u) :
    Anc m.arrow a b ∧ m.arrow v b := by
  induction p with
  | one => exact ⟨.single first,first⟩
  | more _ e nc ih =>
    have next := And.intro (e h) (fun tip => nc h ⟨h.head ih.2,tip⟩)
    exact ⟨ih.1.tail next,next⟩

theorem Path.reverse (p : Path O T a u v b) (h : Fits O T m) (last : m.arrow b v) :
    Anc m.arrow b a := by
  induction p with
  | one => exact .single last
  | more prev _ nc ih =>
    exact (ih ⟨h.max.sym (prev.ends.2 h),fun tip => nc h ⟨tip,h.head last⟩⟩).head last

/-- An uncovered all-circle cycle after R0 would have no collider at
any vertex. Without selection this would force a directed cycle. -/
theorem r5 (f : Fits O T m) (ab : m.edge a b) (p : Path O T a u v b)
    (start : Noncollider O T b a u) (stop : Noncollider O T v b a) : False := by
  have ne := (f.max.ends ab).2.2
  by_cases au : m.tip a u
  · have first : m.arrow a b := ⟨ab,fun tip => start f ⟨tip,au⟩⟩
    have last : m.arrow b v := ⟨f.max.sym (p.ends.2 f),fun tip => stop f ⟨tip,f.head first⟩⟩
    exact ne (f.anc.anti (.single first) (p.reverse f last))
  obtain ⟨path,last⟩ := p.forward f ⟨p.ends.1 f,au⟩
  have back : m.arrow b a := ⟨f.max.sym ab,fun tip => stop f ⟨f.head last,tip⟩⟩
  exact ne (f.anc.anti path (.single back))

theorem r6 (f : Fits O T m) (ab : Tail O T a b) (ba : Tail O T b a) : False :=
  (ba f).2 (f.head (ab f))

theorem r7 (f : Fits O T m) (bc : m.edge b c) (ab : Tail O T a b)
    (nc : Noncollider O T a b c) : Tail O T b c :=
  (r1 f bc (fun _ h => h.head (ab h)) nc).1

theorem r8 (f : Fits O T m) (ac : m.edge a c) (ab : Tail O T a b)
    (bc : Tail O T b c) : Tail O T a c :=
  fun _ h => h.forward (f.adj h ac) ((ReflTransGen.single (ab h)).tail (bc h))

theorem r9 (f : Fits O T m) (ac : m.edge a c) (p : Path O T a u v c)
    (start : Noncollider O T c a u) : Tail O T a c := by
  intro n h
  refine ⟨f.adj h ac,fun tip => ?_⟩
  have first : n.arrow a u := ⟨p.ends.1 h,fun z => start h ⟨tip,z⟩⟩
  exact h.block tip (p.forward h first).1

theorem r10 (f : Fits O T m) (ac : m.edge a c) (bc : Tail O T b c) (dc : Tail O T d c)
    (p : Path O T a u i b) (q : Path O T a v j d) (start : Noncollider O T u a v) :
    Tail O T a c := by
  intro n h
  refine ⟨f.adj h ac,fun tip => ?_⟩
  apply start h
  constructor
  · by_contra no
    exact h.block tip ((p.forward h ⟨p.ends.1 h,no⟩).1.tail (bc h))
  by_contra no
  exact h.block tip ((q.forward h ⟨q.ends.1 h,no⟩).1.tail (dc h))

end CausalEconometrics.LatentDiscovery.PAG
