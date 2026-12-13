import ProfileInference.StaggeredRank

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Design
variable {I T G : Type}

theorem scalarRank (D : Design I T G Unit) :
    D.CellRank ↔ ∀ k : D.Cell, ∃ i, D.group i = some k.val.1 ∧ D.x i k.val.2 () ≠ 0 := by
  constructor
  · intro r k
    by_contra! h
    have e := r k (fun _ => 1) (fun i hi => by simp [h i hi])
    simpa using congrFun e ()
  · intro h k v hv
    obtain ⟨i,hi,ne⟩ := h k
    funext j
    cases j
    exact (mul_eq_zero.mp (by simpa using hv i hi : D.x i k.val.2 () * v () = 0)).resolve_left ne

/-- Separate linear and quadratic slopes require two distinct nonzero doses.
Zero observations add no restriction on a through-origin response. -/
theorem quadraticRank (D : Design I T G (Fin 2))
    (sq : ∀ i t, D.x i t 1 = (D.x i t 0)^2) :
    D.CellRank ↔ ∀ k : D.Cell, ∃ i l, D.group i = some k.val.1 ∧
      D.group l = some k.val.1 ∧ D.x i k.val.2 0 ≠ 0 ∧ D.x l k.val.2 0 ≠ 0 ∧
      D.x i k.val.2 0 ≠ D.x l k.val.2 0 := by
  constructor
  · intro r k
    by_contra h
    have const : ∃ c : ℝ, ∀ i, D.group i = some k.val.1 →
        D.x i k.val.2 0 ≠ 0 → D.x i k.val.2 0 = c := by
      by_cases ex : ∃ i, D.group i = some k.val.1 ∧ D.x i k.val.2 0 ≠ 0
      · obtain ⟨l,hl,nl⟩ := ex
        exact ⟨D.x l k.val.2 0, fun i hi ni => by
          by_contra ne
          exact h ⟨i,l,hi,hl,ni,nl,ne⟩⟩
      · exact ⟨0, fun i hi ni => (ex ⟨i,hi,ni⟩).elim⟩
    obtain ⟨c,hc⟩ := const
    have e := r k ![c, -1] (by
      intro i hi
      rw [Fin.sum_univ_two, sq]
      by_cases z : D.x i k.val.2 0 = 0
      · simp [z]
      · simp [hc i hi z]
        ring)
    simpa using congrFun e 1
  · intro h k v hv
    obtain ⟨i,l,hi,hl,ni,nl,ne⟩ := h k
    have row (u) (hu : D.group u = some k.val.1) (nu : D.x u k.val.2 0 ≠ 0) :
        v 0 + D.x u k.val.2 0 * v 1 = 0 := by
      have z := hv u hu
      rw [Fin.sum_univ_two, sq] at z
      apply (mul_eq_zero.mp (show D.x u k.val.2 0 * (v 0 + D.x u k.val.2 0 * v 1) = 0
        by linarith)).resolve_left nu
    have a := row i hi ni
    have b := row l hl nl
    have z : v 1 = 0 := (mul_eq_zero.mp (show
      (D.x i k.val.2 0 - D.x l k.val.2 0) * v 1 = 0 by linarith)).resolve_left (sub_ne_zero.mpr ne)
    rw [z, mul_zero, add_zero] at a
    funext j
    fin_cases j <;> simp [a,z]

/-- One adopting cohort, two periods, no never-treated comparison. -/
def alone : Design Unit Bool Unit Unit where
  group _ := some ()
  active _ t := t = true
  x _ t _ := if t then 1 else 0
  clock t := if t then 1 else 0

theorem unanchored : alone.Supported ∧ alone.CellRank ∧ ¬ alone.Identified false := by
  refine ⟨?_, (scalarRank _).mpr ?_, ?_⟩
  · intro i t h j
    simp [alone] at h ⊢
    exact h
  · intro k
    exact ⟨(),rfl, by simp [alone, show k.val.2 = true from k.property]⟩
  · intro hid
    let p : alone.Params := (0,0,0,fun _ _ => 1)
    let q : alone.Params := (0,fun t => if t then 1 else 0,0,0)
    have e : alone.matrix false p = alone.matrix false q := by
      funext ⟨i,t⟩
      change alone.predict false p (i,t) = alone.predict false q (i,t)
      cases t <;> simp [predict, nuisance, signal, p, q, alone]
    simpa [p,q] using congrFun (congrFun (hid p q e) ⟨((),true),rfl⟩) ()

end Design

end
end CausalEconometrics.Staggered
