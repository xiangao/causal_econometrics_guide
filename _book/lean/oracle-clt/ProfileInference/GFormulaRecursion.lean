module

public import ProfileInference.GFormulaHistory

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
  (s : ℕ → Set Ω) (G : ℕ → MeasurableSpace Ω) (n : ℕ) (Y : Ω → ℝ)

/-- Start with the observed outcome and successively integrate out
the remaining decisions, working in reverse chronological order. -/
def iterate : ℕ → Ω → ℝ
  | 0 => Y
  | k+1 => (path P s (n-k))[iterate k | G (n-k-1)]

def regression (t : ℕ) := iterate P s G n Y (n-t)

omit [IsFiniteMeasure P] in
theorem recurse (t : ℕ) (ht : t < n) :
    regression P s G n Y t =
      (path P s (t+1))[regression P s G n Y (t+1) | G t] := by
  unfold regression
  rw [show n-t = n-(t+1)+1 by omega,iterate,show n-(n-(t+1)) = t+1 by omega,
    Nat.add_sub_cancel]

omit [IsFiniteMeasure P] in
theorem construct : Regressions P s G n Y (regression P s G n Y) where
  final := by simp [regression,iterate]
  obs := fun t ht => by rw [recurse P s G n Y t ht]; exact stronglyMeasurable_condExp.measurable
  step := fun t ht => (recurse P s G n Y t ht).symm.eventuallyEq

variable {P s G n Y} {V : Ω → ℝ}

theorem Plan.data (h : Plan P s G n Y V) :
    (∫ ω, V ω ∂P) = ∫ ω, iterate P s G n Y n ω ∂P := by
  simpa [regression] using h.formula (construct P s G n Y)

/-- Choices of versions on histories of zero observed probability
cannot change the fitted means on histories reached by the regime. -/
theorem Plan.unique (h : Plan P s G n Y V) {Q R : ℕ → Ω → ℝ}
    (q : Regressions P s G n Y Q) (r : Regressions P s G n Y R)
    {t : ℕ} (ht : t ≤ n) : Q t =ᵐ[path P s t] R t :=
  (h.identify q ht).symm.trans (h.identify r ht)

end
end CausalEconometrics.GFormula
