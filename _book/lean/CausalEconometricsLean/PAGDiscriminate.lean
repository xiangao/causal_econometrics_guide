import CausalEconometricsLean.PAGBasic

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {O S : Set V} {a b c d i j k x y u v w : V}
variable {m n : Mixed V} {T : V → V → Set V → Prop}

/-- Prefix x,...,a,b of a discriminating path for b ending at y.
All vertices strictly between x and b are colliders and parents of y. -/
inductive Disc (O : Set V) (T : V → V → Set V → Prop) (x y : V) : V → V → Prop where
  | first {a b} : Head O T a x → Head O T a b → Tail O T a y → Disc O T x y a b
  | next {i a b} : Disc O T x y i a → Head O T a i → Head O T a b →
      Tail O T a y → Disc O T x y a b

theorem Disc.last (p : Disc O T x y a b) : Head O T a b ∧ Tail O T a y := by
  cases p with
  | first _ h t => exact ⟨h,t⟩
  | next _ _ h t => exact ⟨h,t⟩

theorem Disc.side {A : Set V} {L : V → Prop}
    (p : Disc O T x y a b) (f : Fits O T m) (cl : Closed m.arrow A)
    (hx : x ∈ A) (hy : y ∈ A) (nx : x ∉ S) (pa : Paint m A S L) :
    a ∈ A ∧ (L x ↔ L a) := by
  induction p with
  | first h _ t =>
    have l := cl (t f) hy
    exact ⟨l,pa hx l (f.max.sym (f.edge (h f))) (.inl nx) (.inr (h f))⟩
  | next prev h _ t ih =>
    have l := cl (t f) hy
    exact ⟨l,ih.2.trans (pa ih.1 l (f.edge (prev.last.1 f))
      (.inr (prev.last.1 f)) (.inr (h f)))⟩

theorem discriminate (p : Disc O T x y a b) (f : Fits O T m) (byEdge : m.edge b y)
    (s : Legal O x y S) (sep : Separated m O S x y) :
    colliderAt m a b y ↔ b ∉ S := by
  obtain ⟨A,L,_,cl,hx,hy,sub,pos,neg,pa⟩ := sep
  obtain ⟨ha,link⟩ := p.side f cl hx hy s.2.1 pa
  have impossible (hb : b ∈ A) (l : b ∉ S ∨ m.tip b a) (r : b ∉ S ∨ m.tip b y) :
      False := by
    have ba := p.last.1 f
    have eq := pa ha hb (f.edge ba) (.inr ba) l
    exact neg ((pa hb hy byEdge r (.inl s.2.2)).mp (eq.mp (link.mp pos)))
  refine ⟨fun c h => impossible (sub h) (.inr c.1) (.inr c.2),?_⟩
  intro n
  have out : b ∉ A := fun h => impossible h (.inl n) (.inl n)
  constructor
  · by_contra no
    exact out (cl ⟨f.max.sym (f.edge (p.last.1 f)),no⟩ ha)
  by_contra no
  exact out (cl ⟨byEdge,no⟩ hy)

theorem r4 (p : Disc O T x y a b) (f : Fits O T m) (byEdge : m.edge b y)
    (ox : x ∈ O) (ne : x ≠ y) (s : Legal O x y S) (sep : T x y S) :
    Head O T y b ∧ ((b ∈ S → Tail O T b y) ∧
      (b ∉ S → Head O T b a ∧ Head O T b y)) := by
  have check : ∀ ⦃n⦄, Fits O T n → (colliderAt n a b y ↔ b ∉ S) := by
    intro n h
    exact discriminate p h (f.adj h byEdge) s
      ((h.law ox (f.max.ends byEdge).2.1 ne s).mpr sep)
  refine ⟨?_,?_,?_⟩
  · intro n h
    by_contra no
    have back : n.arrow y b := ⟨h.max.sym (f.adj h byEdge),no⟩
    exact h.block (p.last.1 h) ((ReflTransGen.single (p.last.2 h)).tail back)
  · intro mem n h
    refine ⟨f.adj h byEdge,fun tip => ?_⟩
    apply (check h).mp _ mem
    refine ⟨?_,tip⟩
    by_contra no
    have first : n.arrow b a := ⟨h.max.sym (h.edge (p.last.1 h)),no⟩
    exact h.block tip ((ReflTransGen.single first).tail (p.last.2 h))
  intro out
  exact ⟨fun _ h => ((check h).mpr out).1,fun _ h => ((check h).mpr out).2⟩

end CausalEconometrics.LatentDiscovery.PAG
