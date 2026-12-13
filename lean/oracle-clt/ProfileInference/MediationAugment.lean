import ProfileInference.MediationCell

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}

/-- q is the working regression. w is the working inverse joint probability. -/
def augment (S : Set Ω) (Y q w : Ω → ℝ) := q + w * S.indicator (Y-q)

namespace Cell
variable (h : Cell P G A B Y V)
include h

theorem positive : ∀ᵐ x ∂P, 0 < joint P G A B x := by
  let t := {x | 0 < propensity (P.restrict A) G B x}
  have mt : MeasurableSet[G] t :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  let q := t.indicator (fun _ => (1:ℝ))
  have l : (P.restrict A)[fun _ => (1:ℝ) | G] =ᵐ[P.restrict A] q := by
    rw [condExp_const h.sub]
    filter_upwards [h.pos2] with x p
    exact (Set.indicator_of_mem (show x ∈ t from p) (fun _ => (1:ℝ))).symm
  have z := selected h.sub h.arm (integrable_const _) (measurable_const.indicator mt) l
  filter_upwards [z,h.pos1] with x e p
  have u : propensity P G A x = propensity P G A x * q x := e
  have a : x ∈ t := by
    by_contra r
    simp [q,r] at u
    exact p.ne' u
  exact mul_pos p a

theorem residual {q : Ω → ℝ} (mq : Measurable[G] q) (iq : Integrable q P) :
    P[(A ∩ B).indicator (Y-q) | G] =ᵐ[P]
      joint P G A B * (outcome P G A B Y - q) := by
  have s := h.arm.inter h.med
  have e : (A ∩ B).indicator q = (A ∩ B).indicator (fun _ => (1:ℝ)) * q := by
    ext x;by_cases p : x ∈ A ∩ B <;> simp [p]
  have u := iq.indicator s
  rw [e] at u
  have a := condExp_mul_of_stronglyMeasurable_right mq.stronglyMeasurable u
    ((integrable_const _).indicator s)
  rw [show (A ∩ B).indicator (Y-q) = (A ∩ B).indicator Y - (A ∩ B).indicator q by
    ext x;by_cases p : x ∈ A ∩ B <;> simp [p], mul_sub]
  apply (condExp_sub (h.obs.indicator s) (iq.indicator s) G).trans
  rw [e]
  exact h.total.sub (a.trans (h.mass.mul EventuallyEq.rfl))

theorem drift {q w : Ω → ℝ} (mq : Measurable[G] q) (iq : Integrable q P)
    (mw : Measurable[G] w) (ir : Integrable (w * (A ∩ B).indicator (Y-q)) P) :
    P[augment (A ∩ B) Y q w | G] - P[V | G] =ᵐ[P]
      (1 - w * joint P G A B) * (q - outcome P G A B Y) := by
  have a := condExp_add iq ir G
  rw [condExp_of_stronglyMeasurable h.sub mq.stronglyMeasurable iq] at a
  have b := (condExp_mul_of_stronglyMeasurable_left mw.stronglyMeasurable ir
    ((h.obs.sub iq).indicator (h.arm.inter h.med))).trans
      (EventuallyEq.rfl.mul (h.residual mq iq))
  filter_upwards [a,b,h.identify] with x e r s
  rw [Pi.sub_apply,augment,e,Pi.add_apply,r,s]
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.one_apply]
  ring

theorem robust {q w : Ω → ℝ} (mq : Measurable[G] q) (iq : Integrable q P)
    (mw : Measurable[G] w) (ir : Integrable (w * (A ∩ B).indicator (Y-q)) P)
    (correct : ∀ᵐ x ∂P, q x = outcome P G A B Y x ∨ w x * joint P G A B x = 1) :
    (∫ x, augment (A ∩ B) Y q w x ∂P) = ∫ x, V x ∂P := by
  rw [← integral_condExp h.sub (f := augment _ _ _ _),← integral_condExp h.sub (f := V)]
  apply integral_congr_ae
  filter_upwards [h.drift mq iq mw ir,correct] with x a c
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.one_apply] at a
  apply sub_eq_zero.mp
  rw [a]
  rcases c with l|l <;> simp [l]

end Cell

end
end CausalEconometrics.Mediation
