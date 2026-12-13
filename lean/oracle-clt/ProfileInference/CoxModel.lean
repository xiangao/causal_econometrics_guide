import ProfileInference.CoxFraction

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

structure Regular (D : Design Z J) (P : Measure Z) (τ : ℝ) : Prop where
  mx : ∀ j, Measurable (fun a => D.x a j)
  my : Measurable D.y
  me : Measurable D.event
  time : ∀ a, D.y a ∈ Set.Icc 0 τ
  last : 0 < P {a | τ ≤ D.y a}
  diffuse : ∀ t, ∀ᵐ a ∂P, D.event a = true → D.y a ≠ t
  first : Integrable (fun a => size (D.x a)) P
  mgf : ∀ b, Integrable (D.mass b) P
  tilted : ∀ b, Integrable (D.burden b) P

namespace Regular

variable (h : D.Regular P τ)
include h
omit [IsProbabilityMeasure P]
theorem linMeas (b : J → ℝ) : Measurable (fun a => lin (D.x a) b) :=
  Finset.measurable_sum _ fun j _ => (h.mx j).mul_const _

theorem sizeMeas : Measurable (fun a => size (D.x a)) :=
  Finset.measurable_sum _ fun j _ => (show Measurable (fun a => |D.x a j|) by simpa only [Real.norm_eq_abs] using (h.mx j).norm)

theorem massMeas (b : J → ℝ) : Measurable (D.mass b) := (h.linMeas b).exp

theorem eventSet : MeasurableSet {a | D.event a = true} :=
  h.me (measurableSet_singleton true)

theorem failMeas (b : J → ℝ) : Measurable (D.fail b) :=
  Measurable.ite h.eventSet (h.massMeas b) measurable_const

theorem failInt (b : J → ℝ) : Integrable (D.fail b) P :=
  by
    apply ((h.mgf b).indicator h.eventSet).congr
    filter_upwards with a
    by_cases e : D.event a = true <;> simp [Set.indicator,fail,e]

theorem activeInt (b : J → ℝ) (t : ℝ) : Integrable (D.active b t) P :=
  (h.mgf b).indicator (measurableSet_le measurable_const h.my)

theorem anti (b : J → ℝ) : Antitone (D.risk P b) := by
  intro u v l
  apply integral_mono (h.activeInt b v) (h.activeInt b u)
  intro a
  simp only [active,mass]
  split_ifs <;> first | exact le_rfl | exact (exp_pos _).le | linarith

theorem lastPos (b : J → ℝ) : 0 < D.risk P b τ := by
  have p : 0 ≤ D.active b τ := by
    intro a
    simp only [active,mass,Pi.zero_apply]
    split <;> positivity
  rw [risk,integral_pos_iff_support_of_nonneg p (h.activeInt b τ)]
  exact h.last.trans_le (measure_mono (fun a ha =>
    show D.active b τ a ≠ 0 by rw [active,ite_eq_left (show τ ≤ D.y a from ha)]; exact (exp_pos _).ne'))

theorem riskFormula (b : J → ℝ) (t : ℝ) :
    D.risk P b t = (∫ a, D.mass b a ∂P) - KM.law P D.y (D.mass b) t false := by
  rw [risk,KM.law,← integral_sub (h.mgf b) (KM.markInt h.my (h.mgf b) t false)]
  apply integral_congr_ae
  filter_upwards with a
  simp only [active,KM.count,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> simp_all only [sub_self,sub_zero] <;> linarith

theorem noJump (b : J → ℝ) (t : ℝ) :
    KM.law P D.y (D.fail b) t true = KM.law P D.y (D.fail b) t false := by
  apply integral_congr_ae
  filter_upwards [h.diffuse t] with a k
  by_cases e : D.event a = true
  · simp [KM.count,le_iff_lt_or_eq,k e]
  simp [KM.count,fail,e]

end Regular
end Design

end
end CausalEconometrics.Cox
