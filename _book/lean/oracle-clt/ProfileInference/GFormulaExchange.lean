module

public import ProfileInference.GFormulaStep
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Independence.Integration

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P] {Y W Q : Ω → ℝ} {s : Set Ω}

/-- Apply conditional independence to the indicator of the prescribed
action and the regime outcome. -/
theorem factor [StandardBorelSpace Ω] (g : G ≤ m)
    (f : Ω → ℝ) (mf : Measurable f) (my : Measurable Y)
    (fi : Integrable f P) (yi : Integrable Y P) (prod : Integrable (f*Y) P)
    (ind : CondIndepFun G g f Y P) :
    P[f * Y | G] =ᵐ[P] P[f | G] * P[Y | G] := by
  have e := (condIndepFun_iff_map_prod_eq_prod_map_map mf my).mp ind
  filter_upwards [ae_of_ae_trim g e,condExp_ae_eq_integral_condExpKernel g fi,
    condExp_ae_eq_integral_condExpKernel g yi,condExp_ae_eq_integral_condExpKernel g prod]
    with ω h a b c
  rw [Pi.mul_apply,a,b,c]
  rw [Kernel.prod_apply,Kernel.map_apply _ mf,Kernel.map_apply _ my,
    Kernel.map_apply _ (mf.prodMk my)] at h
  have z := (indepFun_iff_map_prod_eq_prod_map_map mf.aemeasurable my.aemeasurable).mpr h
  exact z.integral_mul_eq_mul_integral mf.stronglyMeasurable.aestronglyMeasurable
    my.stronglyMeasurable.aestronglyMeasurable

theorem ofIndependent [StandardBorelSpace Ω] (g : G ≤ m) (hs : MeasurableSet s)
    (my : Measurable Y) (iy : Integrable Y P)
    (ind : CondIndepFun G g (s.indicator (fun _ => (1:ℝ))) Y P) :
    exchange P G s Y := by
  have e : s.indicator Y = s.indicator (fun _ => (1:ℝ)) * Y := by
    ext x
    by_cases h : x ∈ s <;> simp [h]
  unfold exchange propensity
  rw [e]
  exact factor g _ (measurable_const.indicator hs) my ((integrable_const _).indicator hs)
    iy (e ▸ iy.indicator hs) ind

end
end CausalEconometrics.GFormula
