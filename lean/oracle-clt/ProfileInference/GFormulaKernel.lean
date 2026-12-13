module

public import ProfileInference.GFormulaHistory
public import Mathlib.Probability.Kernel.CondDistrib

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω X L : Type} [m : MeasurableSpace Ω] [x : MeasurableSpace X]
  [MeasurableSpace L] [StandardBorelSpace L] [Nonempty L] {P : Measure Ω}
  [IsFiniteMeasure P] {s : ℕ → Set Ω} {G : ℕ → MeasurableSpace Ω}
  {Y V : Ω → ℝ} {B : Ω → X} {M : Ω → L}

/-- The outcome regression uses the fully adherent group. Its integral
uses the distribution of the intermediate covariate among those who
followed the first decision only. Baselines use the original population. -/
theorem Plan.two (h : Plan P s G 2 Y V)
    (mb : Measurable B) (mm : Measurable M)
    (before : G 0 = x.comap B)
    (after : G 1 = (inferInstance : MeasurableSpace (X × L)).comap (fun ω => (B ω,M ω)))
    (f : X × L → ℝ) (mf : Measurable f)
    (fit : (path P s 2)[Y | G 1] =ᵐ[path P s 2] fun ω => f (B ω,M ω)) :
    (∫ ω, V ω ∂P) =
      ∫ b, ∫ l, f (b,l) ∂condDistrib M B (path P s 1) b ∂P.map B := by
  have meas : Measurable[G 1] (fun ω => f (B ω,M ω)) := by
    rw [after]
    exact mf.comp (Measurable.of_comap_le le_rfl)
  have one : (path P s 1)[V | G 1] =ᵐ[path P s 1] fun ω => f (B ω,M ω) :=
    remove (h.sub (by decide)) (h.action 1 (by decide)) (h.outcome.mono_measure (subset P s 1))
      meas ((condExp_congr_ae h.consistency).trans fit)
      (h.assign 1 (by decide)) (h.overlap 1 (by decide))
  let q := fun b => ∫ l, f (b,l) ∂condDistrib M B (path P s 1) b
  have mq : StronglyMeasurable q := mf.stronglyMeasurable.integral_condDistrib
  have m0 : Measurable[G 0] (q ∘ B) := by
    rw [before]
    exact mq.measurable.comp (Measurable.of_comap_le le_rfl)
  have zero : P[V | G 0] =ᵐ[P] q ∘ B := by
    apply backward (h.nested 0 (by decide)) (h.sub (by decide)) (h.action 0 (by decide))
      h.outcome m0 one _ (h.assign 0 (by decide)) (h.overlap 0 (by decide))
    rw [before]
    exact condExp_prod_ae_eq_integral_condDistrib mb mm.aemeasurable mf.stronglyMeasurable
      (integrable_condExp.congr one)
  rw [integral_map mb.aemeasurable mq.aestronglyMeasurable]
  exact (integral_condExp (h.sub (by decide : 0 ≤ 2))).symm.trans (integral_congr_ae zero)

theorem Plan.observed (h : Plan P s G 2 Y V)
    (mb : Measurable B) (mm : Measurable M)
    (before : G 0 = x.comap B)
    (after : G 1 = (inferInstance : MeasurableSpace (X × L)).comap (fun ω => (B ω,M ω))) :
    (∫ ω, V ω ∂P) =
    ∫ b, ∫ l, ∫ y, y ∂condDistrib Y (fun ω => (B ω,M ω)) (path P s 2) (b,l)
       ∂condDistrib M B (path P s 1) b ∂P.map B := by
  refine h.two mb mm before after _ (stronglyMeasurable_id.integral_kernel.measurable) ?_
  rw [after]
  exact condExp_ae_eq_integral_condDistrib' (mb.prodMk mm)
    ((h.outcome.mono_measure (subset P s 2)).congr h.consistency)

end
end CausalEconometrics.GFormula
