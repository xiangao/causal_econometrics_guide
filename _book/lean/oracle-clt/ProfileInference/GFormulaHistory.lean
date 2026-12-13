module

public import ProfileInference.GFormulaStep

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} [m : MeasurableSpace Ω]

/-- Unnormalized observed law among those adherent before decision t. -/
def path (P : Measure Ω) (s : ℕ → Set Ω) : ℕ → Measure Ω
  | 0 => P
  | n+1 => (path P s n).restrict (s n)

variable (P : Measure Ω) [IsFiniteMeasure P] (s : ℕ → Set Ω)
  (G : ℕ → MeasurableSpace Ω) (n : ℕ) (Y V : Ω → ℝ)

instance finite (t : ℕ) : IsFiniteMeasure (path P s t) := by
  induction t with
  | zero => exact inferInstanceAs (IsFiniteMeasure P)
  | succ i ih => rw [path]; infer_instance

omit [IsFiniteMeasure P] in
theorem adherent (t : ℕ) (hs : ∀ j < t, MeasurableSet (s j)) :
    path P s t = P.restrict (⋂ j < t, s j) := by
  induction t with
  | zero => simp [path]
  | succ i ih =>
    rw [path,ih (fun j hj => hs j (by omega)),Measure.restrict_restrict (hs i (by omega))]
    congr 1
    ext ω
    simp [Nat.le_iff_lt_or_eq,or_imp,forall_and,and_comm]

omit [IsFiniteMeasure P] in
theorem subset (t : ℕ) : path P s t ≤ P := by
  induction t with
  | zero => exact le_rfl
  | succ i ih => exact Measure.restrict_le_self.trans ih

/-- Y is observed. V denotes the potential outcome for the specified
regime. Prefix laws admit arbitrary continuous covariates. -/
structure Plan : Prop where
  action : ∀ t < n, MeasurableSet (s t)
  nested : ∀ t < n, G t ≤ G (t+1)
  last : G n = m
  outcome : Integrable V P
  consistency : V =ᵐ[path P s n] Y
  assign : ∀ t < n, exchange (path P s t) (G t) (s t) V
  overlap : ∀ t < n, ∀ᵐ ω ∂path P s t, 0 < propensity (path P s t) (G t) (s t) ω

structure Regressions (Q : ℕ → Ω → ℝ) : Prop where
  final : Q n = Y
  obs : ∀ t < n, Measurable[G t] (Q t)
  step : ∀ t < n, (path P s (t+1))[Q (t+1) | G t] =ᵐ[path P s (t+1)] Q t

variable {P s G n Y V} {Q : ℕ → Ω → ℝ}

omit [IsFiniteMeasure P] in
theorem Plan.sub (h : Plan P s G n Y V) {t : ℕ} (ht : t ≤ n) : G t ≤ m := by
  induction ht using Nat.decreasingInduction with
  | self => exact h.last.le
  | of_succ i hi ih => exact (h.nested i hi).trans ih

theorem Plan.identify (h : Plan P s G n Y V) (fit : Regressions P s G n Y Q)
    {t : ℕ} (ht : t ≤ n) : (path P s t)[V | G t] =ᵐ[path P s t] Q t := by
  induction ht using Nat.decreasingInduction with
  | self =>
    rw [fit.final,h.last]
    have z := h.outcome.mono_measure (subset P s n)
    exact (condExp_of_aestronglyMeasurable' le_rfl z.1 z).trans h.consistency
  | of_succ i hi ih =>
    exact backward (h.nested i hi) (h.sub hi) (h.action i hi)
      (h.outcome.mono_measure (subset P s i)) (fit.obs i hi)
      ih (fit.step i hi) (h.assign i hi) (h.overlap i hi)

theorem Plan.formula (h : Plan P s G n Y V) (fit : Regressions P s G n Y Q) :
    (∫ ω, V ω ∂P) = ∫ ω, Q 0 ω ∂P := by
  exact (integral_condExp (μ := P) (f := V) (h.sub (Nat.zero_le n))).symm.trans
    (integral_congr_ae (h.identify fit (Nat.zero_le n)))

end
end CausalEconometrics.GFormula
