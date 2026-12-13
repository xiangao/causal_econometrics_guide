import ProfileInference.CoxPower

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
open Timeline
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {d : J → ℝ}
  {Λ : Measure ℝ}
  {n i k : ℕ} {f : Past J → ℝ}
namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data
variable {M : ℝ} (mf : Measurable f) (m : 0 ≤ M) (l : ∀ x, |f x| ≤ M)
include mf m l

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem paidInt (b d : J → ℝ) (k : ℕ) (p : i < n) :
    Integrable (D.paid n b d k f i ∘ draw U) μ := by
  apply (((h.totalInt data n d).const_mul 2).div_const (Real.sqrt n) |>.const_mul M).mono'
    ((h.paidMeas n b d k i mf).comp (Measurable.of_eval data.meas)).aestronglyMeasurable
  filter_upwards with ω
  simp only [Function.comp_apply,paid,Real.norm_eq_abs]
  split
  · exact paymentBound b d _ p _ k m l
  rw [abs_zero];unfold totalSize;positivity

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
theorem dueInt [IsFiniteMeasure Λ] (b d : J → ℝ) (k : ℕ) (p : i < n) :
    Integrable (D.due n b d k f i ∘ Prod.map (draw U) id) (μ.prod Λ) := by
  have md : Measurable (draw U) := Measurable.of_eval data.meas
  apply (((((h.massTotal data n i b d).const_mul 2).div_const (Real.sqrt n)).const_mul M).comp_fst Λ).mono'
    ((h.dueMeas n b d k i mf).comp (md.prodMap measurable_id)).aestronglyMeasurable
  filter_upwards with x
  let z := D.panel (draw U x.1)
  have q : Timeline.weight b z x.2 i ≤ D.mass b (U i x.1) := by
    unfold Timeline.weight;split
    · exact le_rfl
    exact (exp_pos _).le
  simp only [Function.comp_apply,due,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (Timeline.nonneg _ _ _ _)]
  apply (mul_le_mul q (paymentBound b d z p x.2 k m l) (abs_nonneg _) (exp_pos _).le).trans
  dsimp [z]
  exact le_of_eq (by ring)

theorem paidZero (law : D.Hazard P τ b Λ) (d : J → ℝ) (n k : ℕ) :
    (∫ ω, ∑ i ∈ range n, D.paid n b d k f i (draw U ω) ∂μ) = 0 := by
  let := h.finiteHazard law
  have a (i) (p : i ∈ range n) : Integrable (fun ω => D.paid n b d k f i (draw U ω)) μ := h.paidInt data mf m l b d k (mem_range.mp p)
  have c (i) (p : i ∈ range n) : Integrable (fun w => D.due n b d k f i (draw U w.1,w.2)) (μ.prod Λ) := h.dueInt (Λ := Λ) data mf m l b d k (mem_range.mp p)
  rw [integral_finsetSum _ a]
  have e : (∑ i ∈ range n, ∫ ω, D.paid n b d k f i (draw U ω) ∂μ) =
      ∑ i ∈ range n, ∫ w, D.due n b d k f i (draw U w.1,w.2) ∂μ.prod Λ :=
    sum_congr rfl fun i hi => compensate data law i (h.paidMeas n b d k i mf)
      (h.dueMeas n b d k i mf) (a i hi) (c i hi) (D.payRule U n b d k i mf)
  rw [e,← integral_finsetSum _ c]
  exact (integral_eq_zero_of_ae (Eventually.of_forall fun p =>
    Timeline.cancel n b d k f (D.panel (draw U p.1)) p.2))

end Regular
end Design

end
end CausalEconometrics.Cox
