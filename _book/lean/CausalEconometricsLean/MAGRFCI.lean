import CausalEconometricsLean.MAGPrune

namespace CausalEconometrics.LatentDiscovery.Projection

open Relation Discovery.GES

variable {V : Type*}

variable {g : Graph V} {O A U W S : Set V} {a b c d i j k x y : V}
variable {m : Mixed V} {L : V → Prop}

/-- If both extra tests at the separating set still show dependence,
the middle vertex is outside the ancestors used for the separation.
Neither incident adjacency has to belong to the true skeleton. -/
theorem rfciCheck (s : Cut g S x y)
    (left : ¬ Cut g S x b) (right : ¬ Cut g S b y) :
    b ∉ S ∧ ¬ Anc g b x ∧ ¬ Anc g b y ∧ ∀ i ∈ S, ¬ Anc g b i := by
  obtain ⟨U,L,cl,hx,hy,sub,pos,neg,uni⟩ := s
  have outside : b ∉ U := by
    intro hb
    by_cases l : L b
    · exact right ⟨U,L,cl,hb,hy,sub,l,neg,uni⟩
    exact left ⟨U,L,cl,hx,hb,sub,pos,l,uni⟩
  exact ⟨fun h => outside (sub h),fun p => outside (cl.ancestor p hx),fun p => outside (cl.ancestor p hy),
    fun _ hi p => outside (cl.ancestor p (sub hi))⟩

/-- Restrict each separation to conditioning variables that are
ancestors of an endpoint. This also justifies the ancestry interpretation
of membership in a minimal separating set. -/
theorem trimSeparator (s : Cut g S x y) : Cut g (S ∩ pair g x y) x y := by
  obtain ⟨U,L,cl,hx,hy,_,pos,neg,uni⟩ := s
  have c := pairClosed g x y
  refine ⟨pair g x y,L,c,.inl ReflTransGen.refl,.inr ReflTransGen.refl,
    Set.inter_subset_right,pos,neg,?_⟩
  intro b hb i j l r ni nj
  exact uni (pairSub cl hx hy hb) l r
    (fun h => ni ⟨h,c.ancestor (famAnc l) hb⟩)
    (fun h => nj ⟨h,c.ancestor (famAnc r) hb⟩)

theorem minimalAncestors (s : Cut g S x y)
    (minimal : ∀ T ⊆ S, Cut g T x y → S ⊆ T) : S ⊆ pair g x y :=
  (minimal _ Set.inter_subset_left (trimSeparator s)).trans Set.inter_subset_right

end CausalEconometrics.LatentDiscovery.Projection
