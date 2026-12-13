import ProfileInference.RichIVNecessity

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {x m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem momentCongr {q : Ω → ℝ} (e : p =ᵐ[P] q) (Z : Ω → Bool) (Y : Ω → ℝ) :
    moment P (residual Z p) Y = moment P (residual Z q) Y := by
  apply integral_congr_ae
  filter_upwards [e] with ω he
  simp [residual,he]

theorem weightedRange {C : Set Ω} {g : Ω → ℝ} (a : Assignment P m Z p)
    (pos : 0 < P.real C) (mg : MemLp g 2 P)
    {l u : ℝ} (h : ∀ᵐ ω ∂P.restrict C, g ω ∈ Set.Icc l u) :
    (∫ ω in C, propensityVar p ω * g ω ∂P) / (∫ ω in C, propensityVar p ω ∂P) ∈
      Set.Icc l u := by
  have mv : Measurable (propensityVar p) := a.pMeas.mul (measurable_const.sub a.pMeas)
  have vv : MemLp (propensityVar p) 2 P := by
    apply MemLp.of_bound mv.aestronglyMeasurable 1
    filter_upwards [a.overlap,a.variancePositive] with ω b c
    rw [Real.norm_eq_abs,abs_of_pos c,propensityVar]
    nlinarith [b.2]
  have i : Integrable (fun ω => propensityVar p ω * g ω) (P.restrict C) :=
    (vv.integrable_mul mg).integrableOn
  have j : Integrable (propensityVar p) (P.restrict C) := a.varianceInt.integrableOn
  have k := ae_restrict_of_ae (s := C) a.variancePositive
  rw [Set.mem_Icc,le_div_iff₀ (a.relevant pos),div_le_iff₀ (a.relevant pos),
    ← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (j.const_mul l) i
    filter_upwards [h,k] with ω b c
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left b.1 c.le
  · apply integral_mono_ae i (j.const_mul u)
    filter_upwards [h,k] with ω b c
    rw [mul_comm u]
    exact mul_le_mul_of_nonneg_left b.2 c.le

namespace Model
variable {D : Trial Ω} (h : Model m D P p)
include h

theorem sufficient : Valid m P D.Z p D.received D.C := by
  intro Y g r y mg l u bounds
  rw [ratio,h.assignment.richMoment h.complierSet y,h.stage.2]
  exact weightedRange h.assignment h.pos mg bounds

/-- Necessity is uniform over potential outcomes at fixed assignment
and uptake. A single outcome can satisfy the bounds by coincidence. -/
theorem uniform {q : Ω → ℝ} (f : Fit x m P D.Z p q)
    (nz : moment P (residual D.Z q) D.received ≠ 0) :
    Valid m P D.Z q D.received D.C ↔ p =ᵐ[P] q := by
  refine ⟨f.necessary nz,?_⟩
  intro e Y g r y mg l u bounds
  rw [ratio,← momentCongr e,← momentCongr e]
  exact h.sufficient y mg l u bounds

end Model

end
end CausalEconometrics.RichIV
