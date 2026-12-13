import ProfileInference.CoxDensity

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

variable {b : J → ℝ} {Λ : Measure ℝ} {ν : Measure (J → ℝ)}
  [SFinite Λ] [SFinite ν] {w : ℝ × (J → ℝ) → ℝ}

namespace Regular
variable (h : D.Regular P τ) (d : D.Densities P b Λ ν w)
include h d
omit [IsProbabilityMeasure P]

theorem hazardLaw (p : 0 < Λ Set.univ) (l : ∀ᵐ t ∂Λ, t ≤ τ) :
    D.Hazard P τ b Λ := by
  refine ⟨p,l,?_⟩
  intro f m i
  let r (a : Z) := (D.y a,D.x a)
  let k (z : ℝ × (J → ℝ)) := w z * exp (lin z.2 b)
  have mr : Measurable r := h.my.prodMk (Measurable.of_eval h.mx)
  have mk : Measurable k := d.meas.mul ((measurableLin b).comp measurable_snd).exp
  have q (z) : 0 ≤ k z := mul_nonneg (d.pos z) (exp_pos _).le
  have e : D.observed f = {a | D.event a = true}.indicator (Function.uncurry f ∘ r) := by
    ext a
    by_cases j : D.event a = true <;> simp [observed,j,r,Set.indicator]
  rw [e,integrable_indicator_iff h.eventSet] at i
  have den := mk.ennreal_ofReal
  have fin : ∀ᵐ z ∂Λ.prod ν, ENNReal.ofReal (k z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have j := (integrable_map_measure m.aestronglyMeasurable mr.aemeasurable).mpr i
  have eq : (P.restrict {a | D.event a = true}).map r =
      (Λ.prod ν).withDensity (fun z => ENNReal.ofReal (k z)) := d.failures
  rw [eq,integrable_withDensity_iff_integrable_smul' den fin] at j
  simp only [ENNReal.toReal_ofReal (q _),smul_eq_mul] at j
  have a : D.intensity P b f =ᵐ[Λ] (fun t => ∫ x, k (t,x) * Function.uncurry f (t,x) ∂ν) :=
    h.riskDensity d m
  refine ⟨j.integral_prod_left.congr a.symm,?_⟩
  rw [e,integral_indicator h.eventSet,integral_congr_ae a]
  have z := integral_map (μ := P.restrict {a | D.event a = true}) mr.aemeasurable m.aestronglyMeasurable
  rw [eq,integral_withDensity_eq_integral_toReal_smul den fin] at z
  simp only [ENNReal.toReal_ofReal (q _),smul_eq_mul] at z
  exact z.symm.trans (integral_prod _ j)

end Regular
end Design

end
end CausalEconometrics.Cox
