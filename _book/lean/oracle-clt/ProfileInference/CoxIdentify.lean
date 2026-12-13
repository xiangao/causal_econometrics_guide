import ProfileInference.CoxGap

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

/-- Multiplier of the baseline hazard measure when integrating a
function of failure time and the failing subject's covariates. -/
def intensity (D : Design Z J) (P : Measure Z) (b : J → ℝ)
    (f : ℝ → (J → ℝ) → ℝ) (t : ℝ) :=
  ∫ a, D.active b t a * f t (D.x a) ∂P

structure Hazard (D : Design Z J) (P : Measure Z) (τ : ℝ) (b : J → ℝ)
    (Λ : Measure ℝ) : Prop where
  positive : 0 < Λ Set.univ
  horizon : ∀ᵐ t ∂Λ, t ≤ τ
  events : ∀ f, Measurable (Function.uncurry f) → Integrable (D.observed f) P →
    Integrable (D.intensity P b f) Λ ∧
    (∫ a, D.observed f a ∂P) = ∫ t, D.intensity P b f t ∂Λ

namespace Regular
variable (h : D.Regular P τ)
include h

omit [IsProbabilityMeasure P] in
theorem oracleMeas (b : J → ℝ) : Measurable (Function.uncurry (D.oracle P b)) := by
  have m : Measurable (fun x => lin x b) :=
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul_const _
  exact (m.comp measurable_snd).sub ((h.anti b).measurable.comp measurable_fst).log

omit [IsProbabilityMeasure P] in
theorem intensityEq (b c : J → ℝ) (t : ℝ) :
    D.intensity P b (D.oracle P c) t =
      (∫ a, D.active b t a * lin (D.x a) c ∂P) -
      D.risk P b t * log (D.risk P c t) := by
  unfold intensity oracle
  simp_rw [mul_sub]
  rw [integral_sub (h.tiltedInt b c t) ((h.activeInt b t).mul_const _),integral_mul_const]
  rfl

theorem identify {b : J → ℝ} {Λ : Measure ℝ} (law : D.Hazard P τ b Λ)
    (rank : D.Full P τ) (c : J → ℝ) (ne : c ≠ b) :
    D.value P c < D.value P b := by
  obtain ⟨i,x⟩ := law.events _ (h.oracleMeas b) (h.obsInt b)
  obtain ⟨j,y⟩ := law.events _ (h.oracleMeas c) (h.obsInt c)
  let L := D.intensity P b (D.oracle P b) - D.intensity P b (D.oracle P c)
  have l : ∀ᵐ t ∂Λ, 0 < L t := by
    filter_upwards [law.horizon] with t ht
    have g := h.gap rank b c ne ht
    simp_rw [delta,mul_sub] at g
    rw [integral_sub (h.tiltedInt b c t) (h.tiltedInt b b t)] at g
    unfold L
    rw [Pi.sub_apply,h.intensityEq,h.intensityEq]
    linarith
  have s : Function.support L =ᵐ[Λ] Set.univ := by
    filter_upwards [l] with t ht
    exact (iff_true_intro ht.ne')
  rw [value,value,x,y,← sub_pos,← integral_sub i j]
  change 0 < ∫ t, L t ∂Λ
  rw [integral_pos_iff_support_of_nonneg_ae
    (show 0 ≤ᵐ[Λ] L from l.mono fun t ht => ht.le) (i.sub j),measure_congr s]
  exact law.positive

end Regular
end Design

end
end CausalEconometrics.Cox
