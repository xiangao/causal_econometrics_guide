import CausalEconometricsLean.MAGDsep

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {m : Mixed V} {L : V → Prop}

def colliderAt (m : Mixed V) (x b y : V) := m.tip b x ∧ m.tip b y

/-- Any separating set for the endpoints of a two-edge path must
contain its middle vertex exactly when it is a noncollider. -/
theorem triple (h : Maximal m O) (l : m.edge x b) (r : m.edge b y)
    (ok : Legal O x y S) (cut : Separated m O S x y) :
    colliderAt m x b y ↔ b ∉ S := by
  obtain ⟨A,L,_,cl,ax,ay,sub,pos,neg,pa⟩ := cut
  have impossible (ab : b ∈ A) (p : b ∉ S ∨ m.tip b x) (q : b ∉ S ∨ m.tip b y) :
      False := by
    have lb := (pa ax ab l (.inl ok.2.1) p).mp pos
    exact neg ((pa ab ay r q (.inl ok.2.2)).mp lb)
  refine ⟨fun c mem => impossible (sub mem) (.inr c.1) (.inr c.2),?_⟩
  intro n
  have absent : b ∉ A := fun ab => impossible ab (.inl n) (.inl n)
  constructor
  · by_contra no
    exact absent (cl ⟨h.sym l,no⟩ ax)
  by_contra no
  exact absent (cl ⟨r,no⟩ ay)

/-- The preliminary graph may contain extra edges. For each removal
require only a genuine recorded separator, regardless of the search order. -/
def Preliminary (m : Mixed V) (O : Set V) (h : Graph V) (record : V → V → Set V) :=
  ∀ ⦃i j⦄, i ∈ O → j ∈ O → i ≠ j → ¬ h i j →
    Legal O i j (record i j) ∧ Separated m O (record i j) i j

variable {h : Graph V} {record : V → V → Set V}

theorem Preliminary.keeps (d : Preliminary m O h record) (s : Maximal m O)
    (e : m.edge i j) : h i j := by
  by_contra no
  obtain ⟨oi,oj,ne⟩ := s.ends e
  obtain ⟨ok,cut⟩ := d oi oj ne no
  exact adjacentConnected e ok cut

theorem Preliminary.turn (d : Preliminary m O h record) (s : Maximal m O)
    (l : m.edge i j) (r : m.edge j k) (ne : i ≠ k) (col : colliderAt m i j k) :
    h i k ∨ j ∉ record i k := by
  by_cases e : h i k
  · exact .inl e
  obtain ⟨ok,cut⟩ := d (s.ends l).1 (s.ends r).2.1 ne e
  exact .inr ((triple s l r ok cut).mp col)

end CausalEconometrics.LatentDiscovery.Projection
