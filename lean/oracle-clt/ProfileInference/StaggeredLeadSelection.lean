import ProfileInference.StaggeredLeadLeakage

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace HiddenSelection
open Projection

/-- Unit zero is never treated. The three adopters receive doses
one, two and three in both post periods. -/
def D : Schedule (Fin 4) (Fin 4) Unit Unit where
  group i := if i = 0 then none else some ()
  active _ t := 2 ≤ t
  x i t _ := if 2 ≤ t then i.val else 0
  clock t := t.val
  base _ := 1
  prior _ := by decide

def slope (i : Fin 4) : ℝ :=
  if i = 1 then 1 else if i = 2 then -1 else if i = 3 then 1/3 else 0

def M : Model (Fin 4) (Fin 4) Unit Unit where
  toDesign := D.toDesign
  B t _ i := if t = 2 then slope i else if t = 3 then -slope i else 0
  γ := 0
  C := 0
  U := 0

def y (it : Fin 4 × Fin 4) := M.observed it.2 it.1

theorem noTrend (t i : Fin 4) : M.potential t 0 i = 0 := by
  simp [M,Model.potential]

theorem support : M.toDesign.Supported := by
  intro i t hi j
  by_cases e : i = 0
  · simp [M,D,e]
  have a := hi () (by simp [M,D,e])
  exact ite_eq_right a

theorem distinctPaths : Function.Injective (fun i => M.x i) := by
  intro i l e
  have h := congrFun (congrFun e 2) ()
  apply Fin.ext
  simpa [M,D,show (2 : Fin 4) ≤ 2 by decide] using h

theorem pathInfo :
    MeasurableSpace.comap M.x inferInstance = (inferInstance : MeasurableSpace (Fin 4)) := by
  have emb : MeasurableEmbedding M.x :=
    ⟨distinctPaths,measurable_of_finite _,fun _ _ => (Set.toFinite _).measurableSet⟩
  exact emb.comap_eq

/-- The dose path carries full information. On every law giving
positive mass to each unit the conditional slope restriction fails. -/
theorem selectionFails (P : Measure (Fin 4)) [IsProbabilityMeasure P]
    (pos : ∀ i, P {i} ≠ 0) :
    ¬ M.Limited P (MeasurableSpace.comap M.x inferInstance) := by
  rw [pathInfo]
  intro h
  obtain ⟨δ,hd⟩ := M.cohortVersion P
  have eq := h 2 ()
  rw [condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable
    Integrable.of_finite, hd] at eq
  have a := ae_iff_of_countable.mp eq 1 (pos 1)
  have b := ae_iff_of_countable.mp eq 2 (pos 2)
  norm_num [M,D,slope] at a b
  linarith

theorem covered : D.Covered := by
  intro c
  have ex : (D.units c).Nonempty := by
    cases c with
    | none => exact ⟨0,D.member.mpr rfl⟩
    | some k => exact ⟨1,D.member.mpr rfl⟩
  unfold Schedule.count
  exact_mod_cast card_pos.mpr ex

theorem orthogonal (all : Bool) (p : Schedule.Coeff (Fin 4) (Fin 4) Unit Unit) :
    pair (D.reg all p) y = 0 := by
  have post2 : (2 : Fin 4) ≤ 2 := by decide
  have post3 : (2 : Fin 4) ≤ 3 := by decide
  have pre0 : ¬(2 : Fin 4) ≤ 0 := by decide
  have pre1 : ¬(2 : Fin 4) ≤ 1 := by decide
  rw [pair, Fintype.sum_prod_type]
  cases all <;> norm_num [Fin.sum_univ_four,y,M,D,Model.observed,Model.potential,slope,
    Schedule.reg,Schedule.row,post2,post3,pre0,pre1]
  ring

theorem fittedZero (all : Bool) : proj (D.reg all) y = 0 := by
  have hp := (normal (D.reg all) y (ols (D.reg all) y)).trans (orthogonal all _)
  change pair (proj (D.reg all) y) (proj (D.reg all) y) = 0 at hp
  funext it
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_self_nonneg (proj (D.reg all) y i))).mp hp it (mem_univ it))

theorem bothZero (all : Bool) : D.estimate all () 0 y = 0 := by
  rw [D.fittedLead covered (show D.Lead () 0 from ⟨by change ¬(2 : Fin 4) ≤ 0; decide,by decide⟩), fittedZero]
  simp [pair]

end HiddenSelection

end
end CausalEconometrics.Staggered
