import CausalEconometricsLean.PAGMarks

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {W : Type*} {σ : W → V} {m : Mixed V} {i j : W} {S : Set W}

/-- Reindex a graph on the observed labels. -/
def relabel (m : Mixed V) (σ : W → V) : Mixed W :=
  ⟨fun i j => m.edge (σ i) (σ j),fun i j => m.tip (σ i) (σ j)⟩

theorem relabelAnc (inj : Function.Injective σ) (h : Ancestral m) :
    Ancestral (relabel m σ) := by
  have lift {a b} (p : Anc (relabel m σ).arrow a b) :
      Anc m.arrow (σ a) (σ b) := ReflTransGen.lift σ (fun _ _ e => e) p
  refine ⟨fun _ _ p q => inj (h.anti (lift p) (lift q)),?_⟩
  intro i j
  constructor
  · intro tip
    obtain ⟨e,stop⟩ := (h.marks _ _).mp tip
    exact ⟨e,mt lift stop⟩
  rintro ⟨e,no⟩
  by_contra missing
  exact no (.single ⟨e,missing⟩)

theorem relabelSep (inj : Function.Injective σ) (mx : Maximal m (Set.range σ)) :
    Separated (relabel m σ) Set.univ S i j ↔
      Separated m (Set.range σ) (σ '' S) (σ i) (σ j) := by
  constructor
  · rintro ⟨A,L,_,cl,l,r,s,pos,neg,pa⟩
    let M := fun v => ∃ a, σ a = v ∧ L a
    have eq (a : W) : M (σ a) ↔ L a :=
      ⟨fun ⟨b,p,h⟩ => inj p ▸ h,fun h => ⟨a,rfl,h⟩⟩
    refine ⟨σ '' A,M,Set.image_subset_range _ _,?_,⟨_,l,rfl⟩,⟨_,r,rfl⟩,
      Set.image_mono s,(eq i).mpr pos,mt (eq j).mp neg,?_⟩
    · rintro a b e ⟨k,hk,rfl⟩
      obtain ⟨u,rfl⟩ := (mx.ends e.1).1
      exact ⟨u,cl e hk,rfl⟩
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ e p q
    rw [eq,eq]
    exact pa ha hb e (p.imp_left (fun no h => no ⟨_,h,rfl⟩))
      (q.imp_left (fun no h => no ⟨_,h,rfl⟩))
  rintro ⟨A,L,_,cl,l,r,s,pos,neg,pa⟩
  refine ⟨σ ⁻¹' A,L ∘ σ,Set.subset_univ _,fun _ _ e h => cl e h,l,r,
    fun _ h => s ⟨_,h,rfl⟩,pos,neg,?_⟩
  intro a b ha hb e p q
  exact pa ha hb e (p.imp_left (fun no ⟨_,h,p⟩ => no (inj p ▸ h)))
    (q.imp_left (fun no ⟨_,h,p⟩ => no (inj p ▸ h)))

theorem relabelMax (inj : Function.Injective σ) (mx : Maximal m (Set.range σ)) :
    Maximal (relabel m σ) Set.univ := by
  refine ⟨fun _ _ e => mx.sym e,fun i j e => ⟨trivial,trivial,
    fun p => (mx.ends e).2.2 (congrArg σ p)⟩,?_⟩
  intro a b _ _ ne no
  obtain ⟨U,ok,sep⟩ := mx.split (Set.mem_range_self a) (Set.mem_range_self b)
    (inj.ne ne) no
  refine ⟨σ ⁻¹' U,⟨Set.subset_univ _,ok.2.1,ok.2.2⟩,(relabelSep inj mx).mpr ?_⟩
  rw [Set.image_preimage_eq_of_subset ok.1]
  exact sep

end CausalEconometrics.LatentDiscovery.PAG
