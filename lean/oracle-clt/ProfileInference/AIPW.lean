import ProfileInference.AugmentedTarget
import ProfileInference.WorkingVariance

open MeasureTheory
namespace CausalEconometrics.AIPW
open ProfileInference (prob)
open IPWRA (CellMeans Includes target)
noncomputable section

variable {Ω I J K H : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] [Fintype J] [Fintype K] [Fintype H] [DecidableEq H]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    {a p y : I → ℝ} {f : I → H} {m₁ m₀ : H → ℝ}
    (sample : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (z : H → J → ℝ) (x : H → K → ℝ) (h : Model (z ∘ f) (x ∘ f) a p)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      0 < Bootstrap.total (Bootstrap.selected f (1-a) u) p)
    (tr : CellMeans f a y p m₁) (co : CellMeans f (1-a) y p m₀)
    (correct : (∃ d, ∀ u, prob z d u = Bootstrap.propensity f a u p) ∨
      (Includes x m₁ ∧ Includes x m₀))
    (pos : 0 < fullVariance (z ∘ f) (x ∘ f) a y p)
    (rawPos : 0 < rawVariance (z ∘ f) (x ∘ f) a y p)

include sample hp h overlap tr co

include correct pos in
/-- The corrected standard error and the conditional refit are valid
under either specification. The bootstrap also admits 999 draws. -/
theorem birthweightInference :
    IPWRA.Inference P U p (effect (z ∘ f) (x ∘ f) a y) (fullVariance (z ∘ f) (x ∘ f) a y)
      (target f m₁ m₀ p) := by
  rw [← h.identify overlap tr co correct]
  exact IPWRA.Inference.ofSmooth sample hp (h.smoothEffect y) (h.varianceEq y) pos

include correct pos rawPos in
/-- Limiting coverage for the uncorrected standard error in aipw1. -/
theorem birthweightRawCoverage :
    Bootstrap.WorkingCoverage P U p (effect (z ∘ f) (x ∘ f) a y)
      (rawVariance (z ∘ f) (x ∘ f) a y) (target f m₁ m₀ p)
      (fullVariance (z ∘ f) (x ∘ f) a y p) 1.96 := by
  rw [← h.identify overlap tr co correct,(h.varianceEq y).eq_of_nhds]
  rw [(h.varianceEq y).eq_of_nhds] at pos
  exact sample.workingCoverage hp (h.smoothEffect y) (h.rawContinuous y) rawPos pos (by norm_num)

include rawPos in
/-- The raw score standard error is consistent when both models are correct. -/
theorem birthweightRawWald
    (prop : ∃ d, ∀ u, prob z d u = Bootstrap.propensity f a u p)
    (means : Includes x m₁ ∧ Includes x m₀) :
    Influence.WaldLimits P (Bootstrap.fitted U p (effect (z ∘ f) (x ∘ f) a y))
      (Bootstrap.analyticSE U p (rawVariance (z ∘ f) (x ∘ f) a y))
      (target f m₁ m₀ p) (Real.sqrt (rawVariance (z ∘ f) (x ∘ f) a y p)) 1.96 := by
  rw [← h.identify overlap tr co (.inl prop)]
  have eq : rawVariance (z ∘ f) (x ∘ f) a y p = fullVariance (z ∘ f) (x ∘ f) a y p :=
    Finset.sum_congr rfl fun i _ => by rw [h.both overlap tr co prop means]
  exact sample.waldOfVariance hp (h.smoothEffect y) (h.rawContinuous y)
    (eq.trans (h.varianceEq y).eq_of_nhds) rawPos _ (by norm_num)

end
end CausalEconometrics.AIPW
