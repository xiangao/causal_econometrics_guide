import CausalEconometricsLean.PAGSearch

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable [Fintype V] [DecidableEq V] {q : Code V} {x y i j : V} {U S : Finset V}
variable {m : Mixed V} {T : V → V → Set V → Prop} {t : Tests V} {e : RelB V}

variable {nodes : List V} (cover : ∀ i, i ∈ nodes) (f : Fits Set.univ T m)
    (sk : Skeleton e m) (obs : Observes t T)
include cover f sk obs

theorem heads :
    (search e t nodes).all (fun h => h i j) = true ↔ Head Set.univ T i j := by
  rw [List.all_eq_true]
  refine ⟨?_,fun all h mem => all (searchSound f sk obs mem)⟩
  intro all n hn
  obtain ⟨h,mem,rfl⟩ := searchComplete cover f sk obs hn
  exact all h mem

theorem tails (adj : e i j = true) :
    (search e t nodes).all (fun h => !h i j) = true ↔ Tail Set.univ T i j := by
  simp only [List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro all n hn
    obtain ⟨h,mem,rfl⟩ := searchComplete cover f sk obs hn
    exact ⟨adj,Bool.eq_false_iff.mp (all h mem)⟩
  intro all h mem
  exact Bool.eq_false_iff.mpr (all (searchSound f sk obs mem)).2

theorem markSpec (i j : V) :
    let k := mark e (search e t nodes) i j
    (k = 0 ↔ ¬ m.edge i j) ∧ (k = 1 ↔ Circle Set.univ T i j) ∧
    (k = 2 ↔ Head Set.univ T i j) ∧ (k = 3 ↔ Tail Set.univ T i j) := by
  dsimp only [mark]
  by_cases ed : e i j = true
  · have edge := (sk _ _).mp ed
    rw [ambiguity f edge]
    simp only [ed,Bool.not_true,Bool.false_eq_true,if_false]
    have l := heads (i := i) (j := j) cover f sk obs
    have r := tails cover f sk obs ed
    have excl (p : Head Set.univ T i j) (q : Tail Set.univ T i j) : False := (q f).2 (p f)
    split_ifs <;> simp only [edge] <;> norm_num <;> tauto
  have miss := mt (sk i j).mpr ed
  have h : ¬ Head Set.univ T i j := fun p => miss (f.edge (p f))
  have t' : ¬ Tail Set.univ T i j := fun p => miss (p f).1
  have c : ¬ Circle Set.univ T i j := by
    rintro ⟨⟨_,g,p⟩,_⟩
    exact miss (g.adj f (g.edge p))
  simp [Bool.eq_false_iff.mpr ed,miss,h,t',c]

end CausalEconometrics.LatentDiscovery.PAG
