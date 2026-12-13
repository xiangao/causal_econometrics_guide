import CausalEconometricsLean.PAGCompare

namespace CausalEconometrics.LatentDiscovery.PAG

open Relation Discovery.GES Projection

variable {V : Type*}

variable [Fintype V] [DecidableEq V] {q : Code V} {x y i j : V} {U S : Finset V}
variable {m : Mixed V} {T : V → V → Set V → Prop} {t : Tests V} {e : RelB V}

theorem bonesEq (f : Fits Set.univ T m) (obs : Observes t T) : Skeleton (bones t) m := by
  classical
  intro i j
  simp only [bones,decide_eq_true_eq]
  constructor
  · rintro ⟨ne,connected⟩
    by_contra no
    obtain ⟨W,ok,sep⟩ := f.max.split trivial trivial ne no
    have p := (f.law trivial trivial ne ok).mp sep
    have ni : i ∉ W.toFinset := by simpa using ok.2.1
    have nj : j ∉ W.toFinset := by simpa using ok.2.2
    have inTable := (obs i j ne W.toFinset ni nj).mpr (by simpa using p)
    rw [connected W.toFinset ni nj] at inTable
    contradiction
  intro edge
  have ne := (f.max.ends edge).2.2
  refine ⟨ne,?_⟩
  intro W ni nj
  have ok : Legal Set.univ i j ↑W := ⟨Set.subset_univ _,ni,nj⟩
  exact Bool.eq_false_iff.mpr (fun p => adjacentConnected edge ok
    ((f.law trivial trivial ne ok).mpr ((obs i j ne W ni nj).mp p)))

theorem seedHead (f : Fits Set.univ T m) (sk : Skeleton e m) (obs : Observes t T)
    (adj : e i j = true) (s : seed e t i j = true) : Head Set.univ T i j := by
  simp only [seed,decide_eq_true_eq] at s
  obtain ⟨k,ne,edge,W,nj,nk,ni,test⟩ := s
  exact (r0 f (f.max.sym ((sk i j).mp adj)) ((sk i k).mp edge) ne
    (S := ↑W) ⟨Set.subset_univ _,nj,nk⟩ ((obs j k ne W nj nk).mp test) ni).1

theorem unknownIff {nodes : List V} (cover : ∀ i, i ∈ nodes) :
    (i,j) ∈ unknown e t nodes ↔ e i j = true ∧ seed e t i j = false := by
  simp [unknown,cover]

end CausalEconometrics.LatentDiscovery.PAG
