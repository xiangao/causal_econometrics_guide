import CausalEconometricsLean.PAGSeparation

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable [Fintype V] [DecidableEq V] {q : Code V} {x y i j : V} {U S : Finset V}
variable {m : Mixed V} {T : V → V → Set V → Prop} {t : Tests V} {e : RelB V}

def Observes (t : Tests V) (T : V → V → Set V → Prop) :=
  ∀ i j, i ≠ j → ∀ S, i ∉ S → j ∉ S → (t i j S = true ↔ T i j ↑S)

def Skeleton (e : RelB V) (m : Mixed V) := ∀ i j, e i j = true ↔ m.edge i j

omit [Fintype V] [DecidableEq V] in
theorem symOf (f : Fits Set.univ T m) (sk : Skeleton q.edge m)
    ⦃i j : V⦄ (e : q.read.edge i j) : q.read.edge j i :=
  (sk j i).mpr (f.max.sym ((sk i j).mp e))

theorem lawOf (f : Fits Set.univ T m) (sk : Skeleton q.edge m) (obs : Observes t T)
    (matchAll : agrees q t = true) (ne : i ≠ j) {W : Set V} (ok : Legal Set.univ i j W) :
    Separated q.read Set.univ W i j ↔ T i j W := by
  classical
  by_cases edge : q.edge i j = true
  · exact iff_of_false (adjacentConnected (show q.read.edge i j from edge) ok)
      (mt (f.law trivial trivial ne ok).mpr (adjacentConnected ((sk i j).mp edge) ok))
  let P := W.toFinset
  have coe : (↑P : Set V) = W := Set.coe_toFinset W
  have ni : i ∉ P := by simpa [P] using ok.2.1
  have nj : j ∉ P := by simpa [P] using ok.2.2
  simp only [agrees,decide_eq_true_eq] at matchAll
  have c := matchAll i j ne (Bool.eq_false_iff.mpr edge) P ni nj
  rw [← coe,← separationIff (symOf f sk),c,obs _ _ ne P ni nj]

theorem acceptIff (f : Fits Set.univ T m) (sk : Skeleton q.edge m) (obs : Observes t T) :
    (ancestralCheck q && agrees q t) = true ↔ Fits Set.univ T q.read := by
  have ends : ∀ ⦃i j⦄, q.read.edge i j → i ∈ (Set.univ : Set V) ∧
      j ∈ (Set.univ : Set V) ∧ i ≠ j := fun i j e => f.max.ends ((sk i j).mp e)
  rw [Bool.and_eq_true,ancestralIff _ (fun _ e => (ends e).2.2 rfl)]
  constructor
  · rintro ⟨a,all⟩
    have law := fun {i j} (ne : i ≠ j) {W} (ok : Legal Set.univ i j W) =>
      lawOf f sk obs all ne ok
    refine ⟨⟨symOf f sk,ends,?_⟩,a,fun _ _ _ _ _ ne ok => law ne ok⟩
    intro i j l r ne gap
    obtain ⟨W,ok,sep⟩ := f.max.split l r ne (mt (sk i j).mpr gap)
    exact ⟨W,ok,(law ne ok).mpr ((f.law l r ne ok).mp sep)⟩
  intro h
  refine ⟨h.anc,?_⟩
  simp only [agrees,decide_eq_true_eq]
  intro i j ne _ P ni nj
  rw [separationIff h.max.sym,obs _ _ ne P ni nj]
  exact h.law trivial trivial ne ⟨Set.subset_univ _,ni,nj⟩

end CausalEconometrics.LatentDiscovery.PAG
