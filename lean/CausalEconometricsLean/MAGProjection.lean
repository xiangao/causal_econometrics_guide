import CausalEconometricsLean.MAGLift

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {L : V → Prop} {r : V → ℕ}

theorem familyAtHead (ord : Ordered g r) (p : ¬ Anc g x y)
    (fx : family g a x) (ha : a ∈ pair g x y) : x = a := by
  rcases ha with q|q
  · exact noBack ord (famAnc fx) q
  exact (p ((famAnc fx).trans q)).elim

theorem atEndpoint (ord : Ordered g r) (uni : Uniform g U S L)
    (hx : x ∈ U) (ha : a ∈ U) (fx : family g a x) (l : a ∈ pair g x y)
    (free : x ∉ S ∨ (project g O).tip x y) :
    color g S L x ↔ color g S L a := by
  rcases free with n|tip
  · exact (uniformColor uni hx (.inl rfl) n).trans (uniformColor uni ha fx n).symm
  rw [familyAtHead ord tip.2.2.2.2 fx l]

theorem downColors (ord : Ordered g r) (sub : S ⊆ O) (cl : Closed g U)
    (uni : Uniform g U S L) :
    Paint (project g O) (O ∩ U) S (color g S L) := by
  intro i j hi hj e l r
  obtain ⟨a,b,f,h,p⟩ := e.2.2.2
  have q := p.weaken (pairSub cl hi.2 hj.2) (fun _ _ n h => n (sub h)) (pairClosed _ _ _)
  have start := atEndpoint ord uni hi.2 q.left f p.left l
  have stop := atEndpoint ord uni hj.2 q.right h (Or.symm p.right) r
  exact start.trans ((q.same uni).trans stop.symm)

theorem downCut (dag : DAG g) (ox : x ∈ O) (oy : y ∈ O) (ok : Legal O x y S)
    (h : Cut g S x y) : Separated (project g O) O S x y := by
  obtain ⟨r,ord⟩ := dag
  obtain ⟨U,L,cl,hx,hy,sub,l,q,uni⟩ := h
  refine ⟨O ∩ U,color g S L,Set.inter_subset_left,?_,⟨ox,hx⟩,⟨oy,hy⟩,
    fun _ h => ⟨ok.1 h,sub h⟩,⟨x,.inl rfl,ok.2.1,l⟩,
    mt (uniformColor uni hy (.inl rfl) ok.2.2).mp q,downColors ord ok.1 cl uni⟩
  intro i j e h
  exact ⟨e.1.1,cl.ancestor (arrow.mp e).2 h.2⟩

/-- Marginalization, with no selection variables. Every observed
separation is preserved in both directions by the mixed projection. -/
theorem projection (dag : DAG g) (ox : x ∈ O) (oy : y ∈ O) (ok : Legal O x y S) :
    Separated (project g O) O S x y ↔ Cut g S x y :=
  ⟨liftCut,downCut dag ox oy ok⟩

theorem maximal (dag : DAG g) (ox : x ∈ O) (oy : y ∈ O) (ne : x ≠ y) :
    ¬ (project g O).edge x y ↔
      ∃ S, Legal O x y S ∧ Separated (project g O) O S x y := by
  constructor
  · intro no
    have miss : ¬ Link g O x y := fun p => no ⟨ox,oy,ne,p⟩
    exact ⟨_,canonicalLegal,downCut dag ox oy canonicalLegal (splitCanonical miss)⟩
  rintro ⟨S,s,h⟩ e
  exact e.2.2.2.connected s (liftCut h)

end CausalEconometrics.LatentDiscovery.Projection
