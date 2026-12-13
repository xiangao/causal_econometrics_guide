module

public import ProfileInference.PoissonCFMean

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P] {Y W Q : Ω → ℝ} {s : Set Ω}

def propensity (P : Measure Ω) (G : MeasurableSpace Ω) (s : Set Ω) :=
  P[s.indicator (fun _ => (1:ℝ)) | G]

/-- Conditional mean exchangeability for the chosen treatment. -/
def exchange (P : Measure Ω) (G : MeasurableSpace Ω) (s : Set Ω) (Y : Ω → ℝ) :=
  P[s.indicator Y | G] =ᵐ[P] @propensity Ω m P G s * P[Y | G]

/-- Translate a regression computed among those who took the specified
action into a probability-weighted equation under the pre-action law. -/
theorem selected (g : G ≤ m) (hs : MeasurableSet s)
    (y : Integrable Y (P.restrict s)) (q : Measurable[G] Q)
    (reg : (P.restrict s)[Y | G] =ᵐ[P.restrict s] Q) :
    P[s.indicator Y | G] =ᵐ[P] propensity P G s * Q := by
  have iy := (integrable_indicator_iff hs).mpr y
  have iq := (integrable_indicator_iff hs).mpr (integrable_condExp.congr reg)
  have e : P[s.indicator Y | G] =ᵐ[P] P[s.indicator Q | G] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq g iq
      (fun _ _ _ => integrable_condExp.integrableOn) _
      (stronglyMeasurable_condExp.aestronglyMeasurable)
    intro t ht _
    rw [setIntegral_condExp g iy ht,setIntegral_indicator hs,setIntegral_indicator hs,
      ← Measure.restrict_restrict (g t ht),← setIntegral_condExp g y ht]
    exact integral_congr_ae (ae_restrict_of_ae reg)
  have eq : s.indicator Q = s.indicator (fun _ => (1:ℝ)) * Q := by
    ext x
    by_cases h : x ∈ s <;> simp [h]
  rw [eq] at e iq
  exact e.trans (condExp_mul_of_stronglyMeasurable_right q.stronglyMeasurable iq
    ((integrable_const _).indicator hs))

theorem remove (g : G ≤ m) (hs : MeasurableSet s)
    (y : Integrable Y P) (q : Measurable[G] Q)
    (reg : (P.restrict s)[Y | G] =ᵐ[P.restrict s] Q)
    (ex : exchange P G s Y) (pos : ∀ᵐ ω ∂P, 0 < propensity P G s ω) :
    P[Y | G] =ᵐ[P] Q := by
  have e := ex.symm.trans (selected g hs y.restrict q reg)
  filter_upwards [pos,e] with ω h p
  exact mul_left_cancel₀ h.ne' p

theorem backward (g : G ≤ H) (h : H ≤ m) (hs : MeasurableSet s)
    (y : Integrable Y P) (q : Measurable[G] Q)
    (future : (P.restrict s)[Y | H] =ᵐ[P.restrict s] W)
    (reg : (P.restrict s)[W | G] =ᵐ[P.restrict s] Q)
    (ex : exchange P G s Y) (pos : ∀ᵐ ω ∂P, 0 < propensity P G s ω) :
    P[Y | G] =ᵐ[P] Q := by
  apply remove (g.trans h) hs y q _ ex pos
  exact (condExp_condExp_of_le g h).symm.trans ((condExp_congr_ae future).trans reg)

end
end CausalEconometrics.GFormula
