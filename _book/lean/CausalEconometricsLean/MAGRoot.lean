import CausalEconometricsLean.MAGRFCI

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}

def silence (g : Graph V) (v : V) : Graph V := fun a b => g a b ∧ a ≠ v

theorem silenceCut (s : Cut g S x y) (v : V) : Cut (silence g v) S x y := by
  obtain ⟨U,L,cl,hx,hy,sub,l,r,uni⟩ := s
  refine ⟨U,L,fun _ _ e h => cl e.1 h,hx,hy,sub,l,r,?_⟩
  intro b hb i j f q ni nj
  exact uni hb (f.imp_right And.left) (q.imp_right And.left) ni nj

/-- An unobserved root with at most one child can be absorbed into
that child's disturbance without changing any remaining separation. -/
theorem singleChildRoot {v : V} (root : ∀ i, ¬ g i v)
    (only : ∀ i, g v i → i = c) (nx : x ≠ v) (ny : y ≠ v) :
    Cut g S x y ↔ Cut (silence g v) S x y := by
  refine ⟨fun h => silenceCut h v,?_⟩
  rintro ⟨U,L,cl,hx,hy,sub,pos,neg,uni⟩
  let M := fun i => (i = v ∧ color (silence g v) S L c) ∨ (i ≠ v ∧ L i)
  have fixed {i} (ne : i ≠ v) : M i ↔ L i := by simp [M,ne]
  have agree {b i} (hb : b ∈ U) (ne : b ≠ v) (f : family g b i) (n : i ∉ S) :
      M i ↔ color (silence g v) S L b := by
    by_cases iv : i = v
    · subst i
      have e := only b (f.resolve_left (Ne.symm ne))
      simp [M,e]
    have p : family (silence g v) b i := f.imp_right (fun a => ⟨a,iv⟩)
    exact (fixed iv).trans (uniformColor uni hb p n).symm
  refine ⟨insert v U,M,?_,.inr hx,.inr hy,fun _ h => .inr (sub h),
    (fixed nx).mpr pos,mt (fixed ny).mp neg,?_⟩
  · rintro i j e (rfl|h)
    · exact (root i e).elim
    by_cases eq : i = v
    · exact .inl eq
    exact .inr (cl ⟨e,eq⟩ h)
  intro b hb i j l r m n
  by_cases eq : b = v
  · subst b
    have hi := l.resolve_right (root i)
    have hj := r.resolve_right (root j)
    rw [hi,hj]
  have hu := hb.resolve_left eq
  exact (agree hu eq l m).trans (agree hu eq r n).symm

end CausalEconometrics.LatentDiscovery.Projection
