import CausalEconometricsLean.MAGAncestry

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {p q t : V × V} {n : ℕ}

/-- A pair (a,b) labels a family b by an observed member a. Interior
labels (v,v) refer to the whole family of v, including when v is deleted. -/
def Span (g : Graph V) (O : Set V) (p q : V × V) :=
  Joined g (pair g p.1 q.1) O p.2 q.2

inductive Route (g : Graph V) (O A : Set V) : ℕ → V × V → V × V → Prop where
  | one {p q} : Span g O p q → Route g O A 0 p q
  | via {n p q v} : v ∈ A → Span g O p (v,v) → Route g O A n (v,v) q →
      Route g O A (n+1) p q

theorem Span.contract (h : Span g O p q) (k : Span g O q t)
    (bad : Anc g q.1 p.1 ∨ Anc g q.1 t.1) : Span g O p t := by
  have cl := pairClosed g p.1 t.1
  have l : p.1 ∈ pair g p.1 t.1 := Or.inl ReflTransGen.refl
  have r : t.1 ∈ pair g p.1 t.1 := Or.inr ReflTransGen.refl
  exact (Joined.enlarge h (pairSub cl l bad) (pairClosed _ _ _)).trans
    (Joined.enlarge k (pairSub cl bad r) (pairClosed _ _ _))

theorem Route.append (h : Route g O A n p (a,a)) (ha : a ∈ A) (last : Span g O (a,a) q) :
    Route g O A (n+1) p q := by
  generalize e : (a,a) = u at h
  induction h with
  | one s =>
    cases e
    exact .via ha s (.one last)
  | via v s _ ih => exact .via v s (ih e)

theorem Route.first (h : Route g O A n p q) :
    ∃ t, Span g O p t ∧ (∀ u, Span g O u t → Route g O A n u q) := by
  cases h with
  | one s => exact ⟨_,s,fun _ w => .one w⟩
  | via v s r => exact ⟨_,s,fun _ w => .via v w r⟩

/-- Each ancestral family reaches the family of some first observed
descendant by overlaps at hidden vertices. -/
theorem anchor (sub : A ⊆ O) (cl : Closed (project g O).arrow A)
    (h : b ∈ above g A) :
    ∃ v ∈ A, Joined g {i | Anc g i v} O b v := by
  obtain ⟨a,ha,p⟩ := h
  induction p using ReflTransGen.head_induction_on with
  | refl => exact ⟨_,ha,.refl ReflTransGen.refl⟩
  | @head i j e r ih =>
    by_cases hi : i ∈ O
    · exact ⟨i,cl.ancestor (projectAnc hi (sub ha) (r.head e)) ha,.refl ReflTransGen.refl⟩
    obtain ⟨v,hv,path⟩ := ih
    have reach : Anc g i v := ReflTransGen.head e path.left
    exact ⟨v,hv,(Joined.step (U := {k | Anc g k v}) reach path.left hi (.inl rfl) (.inr e)).trans path⟩

end CausalEconometrics.LatentDiscovery.Projection
