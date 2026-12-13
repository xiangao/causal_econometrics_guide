import ProfileInference.CoxIdentify

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

variable {b : J → ℝ} {Λ : Measure ℝ} {ν : Measure (J → ℝ)}
  {w : ℝ × (J → ℝ) → ℝ}

/-- w(t,x) is conditional at-risk probability. With conditionally
independent censoring this is the product of the two left survivals.
ν is the profile law. Neither measure on the left is normalized. -/
structure Densities (D : Design Z J) (P : Measure Z) (b : J → ℝ)
    (Λ : Measure ℝ) (ν : Measure (J → ℝ)) (w : ℝ × (J → ℝ) → ℝ) : Prop where
  meas : Measurable w
  pos : ∀ z, 0 ≤ w z
  atRisk : ∀ᵐ t ∂Λ, (P.restrict {a | t ≤ D.y a}).map D.x =
    ν.withDensity (fun x => ENNReal.ofReal (w (t,x)))
  failures : (P.restrict {a | D.event a = true}).map (fun a => (D.y a,D.x a)) =
    (Λ.prod ν).withDensity (fun z => ENNReal.ofReal (w z * exp (lin z.2 b)))

theorem measurableLin (b : J → ℝ) : Measurable (fun x => lin x b) :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul_const _

namespace Regular
variable (h : D.Regular P τ) (d : D.Densities P b Λ ν w)
include h d

theorem riskDensity {f : ℝ → (J → ℝ) → ℝ} (m : Measurable (Function.uncurry f)) :
    ∀ᵐ t ∂Λ, D.intensity P b f t =
      ∫ x, w (t,x) * exp (lin x b) * f t x ∂ν := by
  filter_upwards [d.atRisk] with t ht
  let g (x) := exp (lin x b) * f t x
  have mg : Measurable g :=
    (measurableLin b).exp.mul (m.comp (measurable_const.prodMk measurable_id))
  have mx : Measurable D.x := Measurable.of_eval h.mx
  have mw : Measurable (fun x => w (t,x)) := d.meas.comp (measurable_const.prodMk measurable_id)
  have l := integral_map (μ := P.restrict {a | t ≤ D.y a}) mx.aemeasurable mg.aestronglyMeasurable
  rw [ht,integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator (measurableSet_le measurable_const h.my)] at l
  simp only [ENNReal.toReal_ofReal (d.pos _),smul_eq_mul,g,← mul_assoc] at l
  rw [l]
  apply integral_congr_ae
  filter_upwards with a
  simp only [Set.indicator,Set.mem_ofPred_eq,active,mass,ite_mul,zero_mul]

end Regular
end Design

end
end CausalEconometrics.Cox
