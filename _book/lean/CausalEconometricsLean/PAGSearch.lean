import CausalEconometricsLean.PAGStart

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable [Fintype V] [DecidableEq V] {q : Code V} {x y i j : V} {U S : Finset V}
variable {m : Mixed V} {T : V → V → Set V → Prop} {t : Tests V} {e : RelB V}

omit [Fintype V] in
theorem choicesCover (target : Graph V) (l : List (V × V)) (a : RelB V)
    (fixed : ∀ i j, (i,j) ∉ l → (a i j = true ↔ target i j)) :
    ∃ h ∈ choices l a, ∀ i j, h i j = true ↔ target i j := by
  classical
  induction l generalizing a with
  | nil => exact ⟨a,by simp [choices],fun i j => fixed i j (by simp)⟩
  | cons p l ih =>
    let v := decide (target p.1 p.2)
    have step : ∀ i j, (i,j) ∉ l → (assign a p v i j = true ↔ target i j) := by
      intro i j no
      by_cases eq : (i,j) = p
      · subst p; simp [assign,v]
      simp only [assign,if_neg eq]
      exact fixed i j (by simp [eq,no])
    obtain ⟨h,mem,good⟩ := ih _ step
    refine ⟨h,?_,good⟩
    rw [choices,List.mem_append]
    cases w : v
    · rw [w] at mem; exact .inl mem
    · rw [w] at mem; exact .inr mem

theorem searchSound {nodes : List V} {h : RelB V} (f : Fits Set.univ T m)
    (sk : Skeleton e m) (obs : Observes t T) (mem : h ∈ search e t nodes) :
    Fits Set.univ T (Code.mk e h).read :=
  (acceptIff (q := ⟨e,h⟩) f sk obs).mp (List.mem_filter.mp mem).2

theorem searchComplete {nodes : List V} (cover : ∀ i, i ∈ nodes) (f : Fits Set.univ T m)
    (sk : Skeleton e m) (obs : Observes t T) {n : Mixed V} (g : Fits Set.univ T n) :
    ∃ h ∈ search e t nodes, (Code.mk e h).read = n := by
  have edges : Skeleton e n := fun i j =>
    (sk i j).trans ⟨f.adj g,g.adj f⟩
  have fixed : ∀ i j, (i,j) ∉ unknown e t nodes → (e i j = true ↔ n.tip i j) := by
    intro i j no
    rw [unknownIff cover] at no
    refine ⟨fun a => seedHead f sk obs a ?_ g,fun tip => (edges i j).mpr (g.edge tip)⟩
    exact Bool.eq_true_of_not_eq_false (fun w => no ⟨a,w⟩)
  obtain ⟨h,mem,good⟩ := choicesCover _ _ _ fixed
  have eq : (Code.mk e h).read = n := by
    have left : (fun i j => e i j = true) = n.edge :=
      funext fun i => funext fun j => propext (edges i j)
    have right : (fun i j => h i j = true) = n.tip :=
      funext fun i => funext fun j => propext (good i j)
    change Mixed.mk (fun i j => e i j = true) (fun i j => h i j = true) = n
    rw [left,right]
  refine ⟨h,List.mem_filter.mpr ⟨mem,?_⟩,eq⟩
  exact (acceptIff (q := ⟨e,h⟩) f sk obs).mpr (by rw [eq];exact g)

end CausalEconometrics.LatentDiscovery.PAG
