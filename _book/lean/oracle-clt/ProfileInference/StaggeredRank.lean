import ProfileInference.StaggeredModel

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Design
variable {I T G J : Type} (D : Design I T G J)

abbrev Params := (I → ℝ) × (T → ℝ) × (Option G → ℝ) × D.Coef

def Pre (t : T) : Prop := ∀ g, ¬ D.active g t

def Anchors (trend : Bool) : Prop :=
  (∃ i, D.group i = none) ∧ ∃ t, D.Pre t ∧
    (trend = true → ∃ s, D.Pre s ∧ D.clock s ≠ D.clock t)

def nuisance (trend : Bool) (p : D.Params) (i : I) (t : T) : ℝ :=
  p.1 i + p.2.1 t + (if trend then p.2.2.1 (D.group i) else 0) * D.clock t

variable [Fintype J]

def predict (trend : Bool) (p : D.Params) (it : I × T) : ℝ :=
  D.nuisance trend p it.1 it.2 + D.signal p.2.2.2 it.1 it.2

theorem signalAdd (p q : D.Coef) (i : I) (t : T) :
    D.signal (p+q) i t = D.signal p i t + D.signal q i t := by
  by_cases h : ∀ g, D.group i = some g → ¬D.active g t
  · simp [D.signal_off _ i t h]
  push Not at h
  obtain ⟨g,e,a⟩ := h
  simp [signal, e, a, mul_add, sum_add_distrib]

theorem signalScale (c : ℝ) (p : D.Coef) (i : I) (t : T) :
    D.signal (c • p) i t = c * D.signal p i t := by
  by_cases h : ∀ g, D.group i = some g → ¬D.active g t
  · simp [D.signal_off _ i t h]
  push Not at h
  obtain ⟨g,e,a⟩ := h
  simp [signal, e, a, mul_sum, mul_left_comm]

def matrix (trend : Bool) : D.Params →ₗ[ℝ] (I × T → ℝ) where
  toFun := D.predict trend
  map_add' p q := by
    funext ⟨i,t⟩
    cases trend <;> simp [predict, nuisance, signalAdd] <;> ring
  map_smul' c p := by
    funext ⟨i,t⟩
    cases trend <;> simp [predict, nuisance, signalScale] <;> ring

def Identified (trend : Bool) : Prop :=
  ∀ p q, D.matrix trend p = D.matrix trend q → p.2.2.2 = q.2.2.2

def CellRank : Prop :=
  ∀ k : D.Cell, ∀ v : J → ℝ,
    (∀ i, D.group i = some k.val.1 → ∑ j, D.x i k.val.2 j * v j = 0) → v = 0

theorem necessary {trend : Bool} (h : D.Identified trend) : D.CellRank := by
  classical
  intro k v hv
  let p : D.Params := (0, 0, 0, fun l => if l = k then v else 0)
  have e : D.matrix trend p = D.matrix trend 0 := by
    rw [map_zero]
    funext ⟨i,t⟩
    change D.nuisance trend p i t + D.signal p.2.2.2 i t = 0
    have hn : D.nuisance trend p i t = 0 := by simp [nuisance, p]
    rw [hn, zero_add]
    by_cases ho : ∀ g, D.group i = some g → ¬ D.active g t
    · exact D.signal_off _ i t ho
    push Not at ho
    obtain ⟨g,hg,ha⟩ := ho
    let l : D.Cell := ⟨(g,t),ha⟩
    change D.signal _ i l.val.2 = 0
    rw [D.signal_cell _ l i hg]
    by_cases he : l = k
    · simp only [p, he, ↓reduceIte]
      exact hv i (he ▸ (show D.group i = some l.val.1 from hg))
    · simp [p, he]
  simpa [p] using congrFun (h p 0 e) k

theorem vanish {trend : Bool} (a : D.Anchors trend) {p : D.Params}
    (h : D.matrix trend p = 0) : ∀ i t, D.nuisance trend p i t = 0 := by
  obtain ⟨⟨o,ho⟩,t,ht,hs⟩ := a
  have zero (i : I) (s : T) (e : ∀ g, D.group i = some g → ¬ D.active g s) :
      D.nuisance trend p i s = 0 := by
    have z : D.nuisance trend p i s + D.signal p.2.2.2 i s = 0 := congrFun h (i,s)
    rwa [D.signal_off _ _ _ e, add_zero] at z
  have ref (s : T) := zero o s (by simp [ho])
  have pre (i : I) (s : T) (e : D.Pre s) := zero i s (fun g _ => e g)
  intro i u
  have it := pre i t ht
  have ot := ref t
  have ou := ref u
  cases trend with
  | false =>
    simp [nuisance] at it ot ou ⊢
    linarith
  | true =>
    obtain ⟨s,ps,ne⟩ := hs rfl
    have is := pre i s ps
    have os := ref s
    simp [nuisance] at it ot ou is os ⊢
    have eq : p.2.2.1 (D.group i) = p.2.2.1 (D.group o) := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (p.2.2.1 (D.group i) - p.2.2.1 (D.group o)) *
        (D.clock s - D.clock t) = 0 by linarith)).resolve_right (sub_ne_zero.mpr ne)
    rw [eq] at it ⊢
    linarith

theorem rankCriterion {trend : Bool} (a : D.Anchors trend) :
    D.Identified trend ↔ D.CellRank := by
  refine ⟨D.necessary, fun r p q e => sub_eq_zero.mp ?_⟩
  have h : D.matrix trend (p-q) = 0 := by rw [map_sub, e, sub_self]
  funext k
  apply r k
  intro i hi
  have z : D.nuisance trend (p-q) i k.val.2 +
      D.signal (p-q).2.2.2 i k.val.2 = 0 := congrFun h (i,k.val.2)
  rw [D.vanish a h, zero_add, D.signal_cell _ k i hi] at z
  exact z

end Design

end
end CausalEconometrics.Staggered
