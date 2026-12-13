import ProfileInference.StackedCoverage

open MeasureTheory
namespace CausalEconometrics.Stacked
open Bootstrap
open IPWRA (CellMeans Includes target)
open ProfileInference (prob)
noncomputable section

variable {Ω I J K H : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] [Fintype J] [LinearOrder J] [Fintype K]
    [Fintype H] [DecidableEq H] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {a p y : I → ℝ} {f : I → H} {m₁ m₀ : H → ℝ}

def CheckedInference (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ)
    (p : I → ℝ) (w : Bool) (z : I → J → ℝ) (x : I → K → ℝ)
    (a y : I → ℝ) (r : Solver I J K) (θ v : ℝ) :=
  let c := checked w z x a y r
  NumericalInference P U p (result w z x a y c) (varianceAt w z x a y c) θ v

variable (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (x : H → K → ℝ)
    (overlap : ∀ u, 0 < total (selected f a u) p ∧ 0 < total (selected f (1-a) u) p)
    (tr : CellMeans f a y p m₁) (co : CellMeans f (1-a) y p m₀)
    (correct : (∃ d, ∀ u, prob z d u = propensity f a u p) ∨
      (Includes x m₁ ∧ Includes x m₀))

include sample hp overlap tr co correct

/-- The proposed fits may depend on sample size and table frequencies.
No convergence or smoothness hypothesis on the proposals is used. -/
theorem checkedAIPW (h : AIPW.Model (z ∘ f) (x ∘ f) a p)
    (pos : 0 < AIPW.fullVariance (z ∘ f) (x ∘ f) a y p) (r : Solver I J K) :
    CheckedInference P U p false (z ∘ f) (x ∘ f) a y r (target f m₁ m₀ p)
      (AIPW.fullVariance (z ∘ f) (x ∘ f) a y p) := by
  rw [← h.identify overlap tr co correct,(h.varianceEq y).eq_of_nhds]
  rw [(h.varianceEq y).eq_of_nhds] at pos
  have reg := regularAIPW h
  exact reg.inference sample hp (reg.precision sample hp y r) pos

theorem checkedIPWRA (h : IPWRA.Model (z ∘ f) (x ∘ f) a p)
    (one : Includes x 1) (pos : 0 < IPWRA.secondMoment (z ∘ f) (x ∘ f) a y p)
    (r : Solver I J K) :
    CheckedInference P U p true (z ∘ f) (x ∘ f) a y r (target f m₁ m₀ p)
      (IPWRA.secondMoment (z ∘ f) (x ∘ f) a y p) := by
  rw [← h.identify overlap one tr co correct,(h.varianceEq y).eq_of_nhds]
  rw [(h.varianceEq y).eq_of_nhds] at pos
  have reg := regularIPWRA h
  exact reg.inference sample hp (reg.precision sample hp y r) pos

end
end CausalEconometrics.Stacked
