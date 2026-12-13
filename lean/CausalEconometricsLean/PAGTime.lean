import CausalEconometricsLean.PAGHidden

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable {O S : Set V} {a b c d i j k x y u v w : V}
variable {m n : Mixed V} {T : V → V → Set V → Prop}

/-- Each pair (a,b) states that a comes before b. It excludes every
directed path from b to a, including paths through other vertices. -/
def Honors (prior : List (V × V)) (m : Mixed V) :=
  ∀ p ∈ prior, ¬ Anc m.arrow p.2 p.1

/-- A temporal restriction at one edge can fix the next edge. -/
theorem timeStep (f : Fits O T m) (ab : m.edge a b) (bc : m.edge b c) (ne : a ≠ c)
    (ok : Legal O a c S) (sep : T a c S) (inside : b ∈ S)
    (time : ¬ Anc m.arrow b a) : m.arrow b c := by
  have tip := (f.anc.marks b a).mpr ⟨f.max.sym ab,time⟩
  exact ⟨bc,fun h => (initial f ab bc ne ok sep).mp ⟨tip,h⟩ inside⟩

theorem originalTime {g : Graph V} (dag : DAG g)
    (ab : (project g O).edge a b) (bc : (project g O).edge b c) (ne : a ≠ c)
    (ok : Legal O a c S) (sep : Cut g S a c) (inside : b ∈ S)
    (time : ¬ Anc g b a) : Anc g b c :=
  (arrow.mp (timeStep (faithfulProjection dag) ab bc ne ok sep inside
    (fun path => time (arrowAncestor path)))).2

variable [Fintype V] [DecidableEq V] {t : Tests V} {e : RelB V} {nodes : List V}

def compatible (q : Code V) (prior : List (V × V)) : Bool :=
  prior.all fun p => decide (p.1 ∉ reach q.arc p.2)

theorem compatibleEq (q : Code V) (prior : List (V × V)) :
    compatible q prior = true ↔ Honors prior q.read := by
  simp only [compatible,List.all_eq_true,decide_eq_true_eq,reaches,arcEq,Honors]

def restricted (e : RelB V) (models : List (RelB V)) (prior : List (V × V)) :=
  models.filter (fun h => compatible (Code.mk e h) prior)

theorem restrictedIff (cover : ∀ i, i ∈ nodes) (f : Fits Set.univ T m)
    (sk : Skeleton e m) (obs : Observes t T) (prior : List (V × V)) :
    (∃ h ∈ restricted e (search e t nodes) prior, (Code.mk e h).read = n) ↔
      Fits Set.univ T n ∧ Honors prior n := by
  constructor
  · rintro ⟨h,mem,rfl⟩
    obtain ⟨base,yes⟩ := List.mem_filter.mp mem
    exact ⟨searchSound f sk obs base,(compatibleEq _ _).mp yes⟩
  rintro ⟨g,honors⟩
  obtain ⟨h,mem,rfl⟩ := searchComplete cover f sk obs g
  exact ⟨h,List.mem_filter.mpr ⟨mem,(compatibleEq _ _).mpr honors⟩,rfl⟩

end CausalEconometrics.LatentDiscovery.PAG
