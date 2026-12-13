import ProfileInference.CoxRefresh

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}

/-- Holding all other rows fixed, a failure payment and its risk-weighted
counterpart must be evaluations of the same function of time and profile. -/
theorem compensate [SFinite Λ] (data : Sample μ P U) (law : D.Hazard P τ b Λ) (i : ℕ)
    {F : (ℕ → Z) → ℝ} {G : (ℕ → Z) × ℝ → ℝ}
    (mf : Measurable F) (mg : Measurable G)
    (a : Integrable (F ∘ draw U) μ)
    (c : Integrable (G ∘ Prod.map (draw U) id) (μ.prod Λ))
    (pay : ∀ ω, ∃ f : ℝ → (J → ℝ) → ℝ, Measurable (Function.uncurry f) ∧
      (∀ z, F (refresh U i (ω,z)) = D.observed f z) ∧
      (∀ z t, G (refresh U i (ω,z),t) = D.active b t z * f t (D.x z))) :
    (∫ ω, F (draw U ω) ∂μ) = ∫ p, G (draw U p.1,p.2) ∂μ.prod Λ := by
  have r := (refreshLaw data i).comp mf
  have s := (refreshTime (Λ := Λ) data i).comp mg
  have u := r.integrable_iff.mpr a
  have v := s.integrable_iff.mpr c
  refine r.integral_eq.symm.trans (Eq.trans ?_ s.integral_eq)
  rw [integral_prod _ u,integral_prod _ v]
  apply integral_congr_ae
  filter_upwards [u.prod_right_ae,v.prod_right_ae] with ω l k
  obtain ⟨f,m,x,y⟩ := pay ω
  have e : (fun z => (F ∘ refresh U i) (ω,z)) = D.observed f := funext x
  rw [e] at l ⊢
  rw [(law.events f m l).2,integral_prod_symm _ k]
  simp only [intensity,Function.comp_apply,y]

end Design

end
end CausalEconometrics.Cox
