import ProfileInference.GFormulaHistory

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

open GFormula
variable {Ω : Type} {H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {s : ℕ → Set Ω} {G : ℕ → MeasurableSpace Ω} {n : ℕ} {Y V : Ω → ℝ}

/-- The current factor removes one adherence restriction. The previous
weight is measurable before the current decision. -/
theorem cancel {a : Set Ω} {W : Ω → ℝ}
    (sub : H ≤ m) (action : MeasurableSet a)
    (assign : exchange P H a V) (pos : ∀ᵐ ω ∂P, 0 < propensity P H a ω)
    (obs : Measurable[H] W) (iv : Integrable V P) (iw : Integrable (W*V) P)
    (after : Integrable ((W / propensity P H a)*V) (P.restrict a)) :
    (∫ ω, ((W / propensity P H a)*V) ω ∂P.restrict a) =
      ∫ ω, (W*V) ω ∂P := by
  have q : Measurable[H] (propensity P H a) := stronglyMeasurable_condExp.measurable
  have e : a.indicator ((W / propensity P H a)*V) = (W / propensity P H a)*a.indicator V := by
    ext ω
    by_cases h : ω ∈ a <;> simp [h]
  have i := (integrable_indicator_iff action).mpr after
  rw [e] at i
  rw [← integral_indicator action,e,← integral_condExp sub,← integral_condExp sub (f := W*V)]
  apply integral_congr_ae
  filter_upwards [pos,assign,condExp_mul_of_stronglyMeasurable_left obs.stronglyMeasurable iw iv,
    condExp_mul_of_stronglyMeasurable_left (obs.div q).stronglyMeasurable i
      (iv.indicator action)] with ω h j b c
  rw [c,b,Pi.mul_apply,Pi.div_apply,j,Pi.mul_apply,Pi.mul_apply]
  field_simp

def raw (P : Measure Ω) (s : ℕ → Set Ω) (G : ℕ → MeasurableSpace Ω) (t : ℕ) (ω : Ω) :=
  ∏ i ∈ range t, (propensity (path P s i) (G i) (s i) ω)⁻¹

omit [IsFiniteMeasure P] in
theorem nextWeight (t : ℕ) :
    raw P s G (t+1) = raw P s G t / propensity (path P s t) (G t) (s t) := by
  ext ω
  simp [raw,prod_range_succ,div_eq_mul_inv,mul_comm]

omit [IsFiniteMeasure P] in
theorem observed (h : Plan P s G n Y V) {t : ℕ} (ht : t ≤ n) :
    Measurable[G t] (raw P s G t) := by
  induction t with
  | zero => exact measurable_const (a := (1:ℝ))
  | succ i ih =>
    rw [nextWeight]
    have u : Measurable[G i] (propensity (path P s i) (G i) (s i)) :=
      stronglyMeasurable_condExp.measurable
    exact ((ih (by omega)).div u).mono (h.nested i ht) le_rfl

omit [IsFiniteMeasure P] in
theorem stabilized (c : ℕ → ℝ) (ω : Ω) :
    (∏ i ∈ range n, c i / propensity (path P s i) (G i) (s i) ω) =
      (∏ i ∈ range n, c i) * raw P s G n ω := by
  simp [raw,div_eq_mul_inv,prod_mul_distrib]

end
end CausalEconometrics.IPTW
