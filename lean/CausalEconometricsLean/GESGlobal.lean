import CausalEconometricsLean.GESRun

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Relation
variable {g h : Graph V} {x y z : V} {t r : V → ℕ}
variable {a b : Graph V} {f s : Graph V → ℝ} [Fintype V]

theorem finiteGraphs : Finite (Graph V) := by
  classical
  apply Finite.of_injective (pairs (V := V))
  intro i j eq
  funext x y
  apply propext
  have e := congrArg (fun S : Finset (V × V) => (x,y) ∈ S) eq
  simpa [pairs] using e

theorem endpoint (s : Graph V → ℝ) (step : Graph V → Graph V → Prop)
    (better : ∀ u v, step u v → s u < s v) (a : Graph V) :
    ∃ b, ReflTransGen step a b ∧ ∀ v, ¬ step b v := by
  classical
  letI : Finite (Graph V) := finiteGraphs
  letI := Fintype.ofFinite (Graph V)
  let B := Finset.univ.filter (ReflTransGen step a)
  obtain ⟨b,h,top⟩ := B.exists_max_image s
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩⟩
  have path := (Finset.mem_filter.mp h).2
  refine ⟨b,path,?_⟩
  intro v e
  exact not_lt_of_ge (top v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,path.tail e⟩))
    (better b v e)

theorem existsSearch (s : Graph V → ℝ) (da : DAG a) : ∃ b, Search s a b := by
  obtain ⟨mid,p,stop⟩ := endpoint s (Up s) (fun _ _ e => e.2) a
  obtain ⟨b,q,done⟩ := endpoint s (Down s) (fun _ _ e => e.2) mid
  exact ⟨b,da,mid,p,stop,q,done⟩

/-- On the simultaneous sign event, a global score maximizer must
already be a terminal state in both phases. -/
theorem maximizers (p : Population g f) (dg : DAG g) (localScore : Signs g s)
    (db : DAG b) : (∀ v, DAG v → s v ≤ s b) ↔ Same g b := by
  classical
  have any {u : Graph V} (du : DAG u) (top : ∀ v, DAG v → s v ≤ s u) : Same g u := by
    apply (recovery p dg localScore (a := u) _).2
    exact ⟨du,u,.refl,fun v e => not_lt_of_ge (top v e.1.2.1) e.2,
      .refl,fun v e => not_lt_of_ge (top v e.1.1) e.2⟩
  refine ⟨any db,?_⟩
  intro gb
  letI : Finite (Graph V) := finiteGraphs
  letI := Fintype.ofFinite (Graph V)
  obtain ⟨v,h,max⟩ := (Finset.univ.filter DAG).exists_max_image s
    ⟨g,Finset.mem_filter.mpr ⟨Finset.mem_univ _,dg⟩⟩
  have dv := (Finset.mem_filter.mp h).2
  have top (j) (dj : DAG j) := max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,dj⟩)
  have same := (any dv top).symm.trans gb
  exact fun j dj => (top j dj).trans_eq (localScore.equiv dv db same)

/-- A third phase requiring strict improvement cannot leave this class. -/
theorem noTurn (p : Population g f) (dg : DAG g) (localScore : Signs g s)
    (run : Search s a b) (dh : DAG h) : ¬ s b < s h := by
  obtain ⟨db,same⟩ := recovery p dg localScore run
  exact not_lt_of_ge ((maximizers p dg localScore db).mpr same h dh)

end CausalEconometrics.Discovery.GES
