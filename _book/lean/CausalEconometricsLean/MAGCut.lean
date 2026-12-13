import CausalEconometricsLean.MAGFamilies

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {L : V → Prop}

def Uniform (g : Graph V) (U S : Set V) (L : V → Prop) :=
  ∀ ⦃b⦄, b ∈ U → ∀ ⦃i j⦄, family g b i → family g b j →
    i ∉ S → j ∉ S → (L i ↔ L j)

def color (g : Graph V) (S : Set V) (L : V → Prop) (b : V) :=
  ∃ i, family g b i ∧ i ∉ S ∧ L i

theorem uniformColor (h : Uniform g U S L) (hb : b ∈ U) (p : family g b i) (n : i ∉ S) :
    color g S L b ↔ L i := by
  exact ⟨fun ⟨_,q,m,l⟩ => (h hb q p m n).mp l,fun l => ⟨i,p,n,l⟩⟩

theorem Joined.same (p : Joined g U S a b) (h : Uniform g U S L) :
    color g S L a ↔ color g S L b := by
  have q := p.path
  clear p
  induction q with
  | refl => exact Iff.rfl
  | tail _ e ih =>
    obtain ⟨u,v,i,n,m,k⟩ := e
    exact ih.trans ((uniformColor h u m n).trans (uniformColor h v k n).symm)

theorem cutOfSplit (cl : Closed g U) (hx : x ∈ U) (hy : y ∈ U) (sub : S ⊆ U)
    (no : ¬ Joined g U S x y) : Cut g S x y := by
  refine ⟨U,Joined g U S x,cl,hx,hy,sub,.refl hx,no,?_⟩
  intro b hb i j fi fj ni nj
  have p := Joined.step (cl.ancestor (famAnc fi) hb) hb ni (.inl rfl) fi
  have q := Joined.step (cl.ancestor (famAnc fj) hb) hb nj (.inl rfl) fj
  exact ⟨fun z => (z.trans p).trans q.symm,fun z => (z.trans q).trans p.symm⟩

/-- Cut is exactly disconnection in the ancestral moral graph. -/
theorem ancestralCut (nx : x ∉ S) (ny : y ∉ S) :
    Cut g S x y ↔ ¬ Joined g (above g (insert x (insert y S))) S x y := by
  constructor
  · rintro ⟨U,L,cl,hx,hy,sub,l,r,uni⟩ p
    have incl : above g (insert x (insert y S)) ⊆ U := by
      rintro i ⟨j,h,a⟩
      apply cl.ancestor a
      rcases h with rfl|rfl|m
      · exact hx
      · exact hy
      exact sub m
    have q := p.enlarge incl (aboveClosed _ _)
    exact r ((uniformColor uni hy (.inl rfl) ny).mp
      ((q.same uni).mp ⟨x,.inl rfl,nx,l⟩))
  exact cutOfSplit (aboveClosed _ _) (selfAbove _ (.inl rfl)) (selfAbove _ (.inr (.inl rfl)))
    (fun _ h => selfAbove _ (.inr (.inr h)))

end CausalEconometrics.LatentDiscovery.Projection
