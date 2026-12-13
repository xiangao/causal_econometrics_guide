import CausalEconometricsLean.MAGConnect

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {p q t : V × V} {n : ℕ}
variable {L : V → Prop}

/-- Split the ancestor graph into two colors. A conditioned vertex
can pass color through arrowheads only. This connects exactly the
surviving ends of collider paths in the augmented graph. -/
def Paint (m : Mixed V) (A S : Set V) (L : V → Prop) :=
  ∀ ⦃i j⦄, i ∈ A → j ∈ A → m.edge i j →
    (i ∉ S ∨ m.tip i j) → (j ∉ S ∨ m.tip j i) → (L i ↔ L j)

def Separated (m : Mixed V) (O S : Set V) (x y : V) :=
  ∃ (A : Set V) (L : V → Prop), A ⊆ O ∧ Closed m.arrow A ∧ x ∈ A ∧ y ∈ A ∧
    S ⊆ A ∧ L x ∧ ¬ L y ∧ Paint m A S L

def passes (g : Graph V) (S : Set V) (i j : V) := i ∉ S ∨ ¬ Anc g i j

theorem atTip (e : (project g O).edge i j) (p : passes g S i j) :
    i ∉ S ∨ (project g O).tip i j :=
  p.imp_right (fun h => ⟨e.1,e.2.1,e.2.2.1,e.2.2.2,h⟩)

theorem Span.agree (h : Span g O p q) (sub : A ⊆ O)
    (pa : Paint (project g O) A S L)
    (l : p.1 ∈ A) (r : q.1 ∈ A) (fl : family g p.2 p.1) (fr : family g q.2 q.1)
    (pl : passes g S p.1 q.1) (pr : passes g S q.1 p.1) :
    L p.1 ↔ L q.1 := by
  by_cases eq : p.1 = q.1
  · rw [eq]
  have e : (project g O).edge p.1 q.1 := ⟨sub l,sub r,eq,p.2,q.2,fl,fr,h⟩
  exact pa l r e (atTip e pl) (atTip (symmetric e) pr)

/-- On a shortest route, an interior vertex cannot be an ancestor
of either neighbor. Contracting the two spans would shorten the route. -/
theorem Route.agree (h : Route g O A n p q) (sub : A ⊆ O)
    (pa : Paint (project g O) A S L) (l : p.1 ∈ A) (r : q.1 ∈ A)
    (fl : family g p.2 p.1) (fr : family g q.2 q.1) (right : q.1 ∉ S)
    (short : ∀ k < n, ¬ Route g O A k p q)
    (firstPass : ∀ t, Span g O p t → (∀ u, Span g O u t → Route g O A n u q) →
      passes g S p.1 t.1) :
    L p.1 ↔ L q.1 := by
  induction h with
  | one s =>
    exact s.agree sub pa l r fl fr (firstPass _ s (fun _ w => .one w)) (.inl right)
  | @via m u w v hv s tail ih =>
    have no (t) (e : Span g O (v,v) t) (f : ∀ z, Span g O z t → Route g O A m z w)
        (bad : Anc g v u.1 ∨ Anc g v t.1) : False :=
      short m (Nat.lt_succ_self _) (f _ (s.contract e bad))
    have back : ¬ Anc g v u.1 := by
      obtain ⟨t,e,f⟩ := tail.first
      exact fun p => no t e f (.inl p)
    have front := firstPass _ s (fun _ a => .via hv a tail)
    refine (s.agree sub pa l hv fl (.inl rfl) front (.inr back)).trans ?_
    exact ih hv r (.inl rfl) fr right
      (fun k lt path => short (k+1) (Nat.succ_lt_succ lt) (.via hv s path))
      (fun t e f => .inr (fun p => no t e f (.inr p)))

end CausalEconometrics.LatentDiscovery.Projection
