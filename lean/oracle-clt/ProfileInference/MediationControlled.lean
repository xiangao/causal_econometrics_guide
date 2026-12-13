import ProfileInference.MediationAugment

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}
namespace Cell
variable (h : Cell P G A B Y V)
include h

theorem ipw {w : Ω → ℝ} (mw : Measurable[G] w)
    (iw : Integrable (w * (A ∩ B).indicator Y) P)
    (valid : ∀ᵐ x ∂P, w x * joint P G A B x = 1) :
    (∫ x, w x * (A ∩ B).indicator Y x ∂P) = ∫ x, V x ∂P := by
  have a := h.robust (q := fun _ => 0) measurable_const (integrable_const _)
    mw (by simpa only [show (fun _ : Ω => (0:ℝ)) = 0 from rfl,sub_zero] using iw)
    (valid.mono fun _ v => Or.inr v)
  simpa only [augment,show (fun _ : Ω => (0:ℝ)) = 0 from rfl,sub_zero,zero_add,
    Pi.mul_apply] using a

theorem weighted (iw : Integrable ((joint P G A B)⁻¹ * (A ∩ B).indicator Y) P) :
    (∫ x, (joint P G A B x)⁻¹ * (A ∩ B).indicator Y x ∂P) = ∫ x, V x ∂P :=
  h.ipw (w := (joint P G A B)⁻¹)
    (Measurable.inv (stronglyMeasurable_condExp.measurable.mul
      stronglyMeasurable_condExp.measurable)) iw
    (h.positive.mono fun _ p => inv_mul_cancel₀ p.ne')

variable {C : Set Ω} {W : Ω → ℝ} (g : Cell P G C B Y W)
include g

theorem controlled :
    (∫ x, outcome P G A B Y x - outcome P G C B Y x ∂P) = ∫ x, V x-W x ∂P := by
  rw [integral_sub (integrable_condExp.congr h.identify) (integrable_condExp.congr g.identify),
    h.standardize,g.standardize,integral_sub h.pot g.pot]

theorem contrast
    (iw : Integrable ((joint P G A B)⁻¹ * (A ∩ B).indicator Y) P)
    (iv : Integrable ((joint P G C B)⁻¹ * (C ∩ B).indicator Y) P) :
    (∫ x, (joint P G A B x)⁻¹ * (A ∩ B).indicator Y x -
      (joint P G C B x)⁻¹ * (C ∩ B).indicator Y x ∂P) = ∫ x, V x-W x ∂P := by
  exact (integral_sub iw iv).trans (by
    rw [integral_sub h.pot g.pot];exact congrArg₂ (· - ·) (h.weighted iw) (g.weighted iv))

end Cell

end
end CausalEconometrics.Mediation
