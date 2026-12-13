import CausalEconometricsLean.MAGColliders

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {L : V → Prop}

theorem endsAgree (sub : A ⊆ O) (cl : Closed (project g O).arrow A)
    (pa : Paint (project g O) A S L) (path : Joined g (above g A) O a b)
    (l : x ∈ A) (r : y ∈ A) (fl : family g a x) (fr : family g b y)
    (nx : x ∉ S) (ny : y ∉ S) : L x ↔ L y := by
  classical
  have existsRoute := connect sub cl path x y
  exact (Nat.find_spec existsRoute).agree sub pa l r fl fr ny
    (fun _ lt => Nat.find_min existsRoute lt) (fun _ _ _ => .inl nx)

theorem observedAbove (sub : A ⊆ O) (cl : Closed (project g O).arrow A)
    (hi : i ∈ above g A) (oi : i ∈ O) : i ∈ A := by
  obtain ⟨v,av,p⟩ := hi
  exact cl.ancestor (projectAnc oi (sub av) p) av

/-- Extend a partition from the projection to the full ancestor graph.
Each component of families joined through hidden vertices gets a common
color from its unconditioned observed members, if there are any. -/
theorem liftColors (sub : A ⊆ O) (cl : Closed (project g O).arrow A)
    (pa : Paint (project g O) A S L) :
    ∃ M, Uniform g (above g A) S M ∧ ∀ i ∈ A, M i ↔ L i := by
  let R := fun b => ∃ i ∈ A, i ∉ S ∧ L i ∧ ∃ a, family g a i ∧ Joined g (above g A) O a b
  let M := fun i => (i ∈ O ∧ L i) ∨ (i ∉ O ∧ R i)
  have fixed {i} (oi : i ∈ O) : M i ↔ L i := by simp [M,oi]
  have step {b i} (hb : b ∈ above g A) (f : family g b i) (n : i ∉ S) : M i ↔ R b := by
    have hi := (aboveClosed g A).ancestor (famAnc f) hb
    by_cases oi : i ∈ O
    · rw [fixed oi]
      have ai := observedAbove sub cl hi oi
      refine ⟨fun l => ⟨i,ai,n,l,b,f,.refl hb⟩,?_⟩
      rintro ⟨j,aj,m,l,a,e,p⟩
      exact (endsAgree sub cl pa p aj ai e f m n).mp l
    have eq : M i ↔ R i := by simp [M,oi]
    rw [eq]
    have p := Joined.step hi hb oi (.inl rfl) f
    exact ⟨fun ⟨j,aj,m,l,a,e,q⟩ => ⟨j,aj,m,l,a,e,q.trans p⟩,
      fun ⟨j,aj,m,l,a,e,q⟩ => ⟨j,aj,m,l,a,e,q.trans p.symm⟩⟩
  refine ⟨M,?_,fun _ ai => fixed (sub ai)⟩
  intro b hb i j f e m n
  exact (step hb f m).trans (step hb e n).symm

theorem liftCut (h : Separated (project g O) O S x y) : Cut g S x y := by
  obtain ⟨A,L,sub,cl,ax,ay,sa,l,r,pa⟩ := h
  obtain ⟨M,uni,fix⟩ := liftColors sub cl pa
  exact ⟨above g A,M,aboveClosed _ _,selfAbove _ ax,selfAbove _ ay,
    fun _ h => selfAbove _ (sa h),(fix x ax).mpr l,mt (fix y ay).mp r,uni⟩

end CausalEconometrics.LatentDiscovery.Projection
