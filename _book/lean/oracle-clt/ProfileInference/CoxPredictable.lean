import ProfileInference.CoxProduct

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential
open Complex

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {X : ℕ → Ω → ℝ} {B : Ω → ℝ}

/-- At each step the bound and previous increments are known.
The conditional mean is expressed through bounded predictable tests. -/
structure Centered (P : Measure Ω) (n : ℕ) (X : ℕ → Ω → ℝ) (B : Ω → ℝ) : Prop where
  mx : ∀ i < n, Measurable (X i)
  mb : Measurable B
  control : ∀ᵐ ω ∂P, ∀ i < n, |X i ω| ≤ B ω
  history : ∀ i < n, ∃ H : MeasurableSpace Ω, Measurable[H] B ∧
    (∀ j < i, Measurable[H] (X j)) ∧ ∀ f : Ω → ℂ, Measurable[H] f →
      (∃ M, ∀ᵐ ω ∂P, ‖f ω‖ ≤ M) → (∫ ω, f ω * ↑(X i ω) ∂P) = 0

def account (X : ℕ → Ω → ℝ) (B : Ω → ℝ) (K : ℝ) (k : ℕ) (ω : Ω) :=
  capital (stopped (fun j => X j ω) (B ω) K) k

omit m [IsProbabilityMeasure P] in
theorem testMeas {H : MeasurableSpace Ω} (s : Measurable[H] B) {k : ℕ}
    (l : ∀ i < k, Measurable[H] (X i)) (K : ℝ) :
    MeasurableSet[H] {ω | B ω ≤ 1 ∧ energy (fun j => X j ω) k ≤ K} := by
  have e : Measurable[H] (fun ω => energy (fun j => X j ω) k) :=
    Finset.measurable_sum (f := fun i ω => (X i ω)^2) (range k) fun i hi => (l i (mem_range.mp hi)).pow_const _
  exact (measurableSet_le s measurable_const).inter (measurableSet_le e measurable_const)

omit m [IsProbabilityMeasure P] in
theorem accountMeas {H : MeasurableSpace Ω} (s : Measurable[H] B) {k : ℕ}
    (l : ∀ i < k, Measurable[H] (X i)) (K : ℝ) :
    Measurable[H] (account X B K k) := by
  refine Finset.measurable_prod (f := fun i ω => jump (stopped (fun j => X j ω) (B ω) K i)) (range k) ?_
  intro i hi
  have a := mem_range.mp hi
  have r : Measurable[H] (fun ω => stopped (fun j => X j ω) (B ω) K i) :=
    Measurable.ite (testMeas s (fun j h => l j (h.trans a)) K) (l i a) measurable_const
  exact measurable_const.add (r.complex_ofReal.mul_const I)

namespace Centered
variable (h : Centered P n X B)
include h

omit [IsProbabilityMeasure P] in
theorem accountBound {k : ℕ} (a : k ≤ n) {K : ℝ} (p : 0 ≤ K) :
    ∀ᵐ ω ∂P, ‖account X B K k ω‖ ≤ Real.exp ((K+1)/2) := by
  filter_upwards [h.control] with ω l
  exact (bound _ _).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (stoppedCost p (fun i hi => l i (hi.trans_le a))) (by norm_num)))

theorem accountInt {k : ℕ} (a : k ≤ n) {K : ℝ} (p : 0 ≤ K) : Integrable (account X B K k) P :=
  Integrable.of_bound (accountMeas h.mb (fun i hi => h.mx i (hi.trans_le a)) K).aestronglyMeasurable
    _ (h.accountBound a p)

end Centered

end Sequential

end
end CausalEconometrics.Cox
