module

public import ProfileInference.GFormulaStep

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P] {Y W Q : Ω → ℝ} {s : Set Ω}

/-- A history group of positive mass never receives the prescribed
action. Even the mean-exchangeability equation leaves the potential
outcome unrestricted on that group. -/
theorem hole (g : G ≤ m) (hs : MeasurableSet s) {B : Set Ω}
    (hb : MeasurableSet[G] B) (mass : 0 < P.real B) (none : Disjoint s B) :
    ∀ target : ℝ, ∃ V : Ω → ℝ, Integrable V P ∧ V =ᵐ[P.restrict s] 0 ∧
      exchange P G s V ∧ (∫ ω, V ω ∂P) = target := by
  intro target
  let c := target / P.real B
  let V := B.indicator (fun _ => c)
  have iv : Integrable V P := (integrable_const _).indicator (g B hb)
  have z : ∀ ω ∈ s, V ω = 0 :=
    fun ω h => Set.indicator_of_notMem (Set.disjoint_left.mp none h) _
  have eq : s.indicator V = 0 := by
    ext ω
    by_cases h : ω ∈ s <;> simp [h,z]
  have i : s.indicator (fun _ => (1:ℝ)) * V = 0 := by
    ext ω
    by_cases h : ω ∈ s <;> simp [h,z]
  have mv : StronglyMeasurable[G] V := (measurable_const.indicator hb).stronglyMeasurable
  refine ⟨V,iv,(ae_restrict_mem hs).mono z,?_,?_⟩
  · unfold exchange propensity
    rw [condExp_of_stronglyMeasurable g mv iv,eq,← i]
    exact condExp_mul_of_stronglyMeasurable_right mv (i.symm ▸ integrable_zero _ _ _)
      ((integrable_const _).indicator hs)
  · rw [integral_indicator (g B hb),setIntegral_const,smul_eq_mul]
    exact mul_div_cancel₀ _ mass.ne'

end
end CausalEconometrics.GFormula
