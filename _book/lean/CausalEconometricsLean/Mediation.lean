import Mathlib

namespace CausalEconometrics.Mediation

/-- For a binary mediator within a baseline stratum, the own-mediator mean
minus the independent-draw mean is the covariance of the natural mediator
with the individual's response to changing the mediator. -/
theorem mediatorDependence {ι : Type*} [Fintype ι] (w m y0 y1 : ι → ℝ)
    (p : ℝ) (mean : ∑ i, w i*m i = p) (mass : ∑ i, w i = 1) :
    (∑ i, w i*(y0 i + m i*(y1 i-y0 i))) -
      (∑ i, w i*(y0 i + p*(y1 i-y0 i))) =
    ∑ i, w i*(m i-p)*((y1 i-y0 i)-(∑ j, w j*(y1 j-y0 j))) := by
  let avg := ∑ j, w j*(y1 j-y0 j)
  have h (i : ι) : w i*(m i-p)*((y1 i-y0 i)-avg) =
      (w i*(y0 i + m i*(y1 i-y0 i)) - w i*(y0 i+p*(y1 i-y0 i))) -
        (w i*m i*avg - w i*(p*avg)) := by ring
  change _ = ∑ i, w i*(m i-p)*((y1 i-y0 i)-avg)
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, mean, mass, one_mul, sub_self, sub_zero]

/-- In the linear model with treatment-mediator interaction k, the indirect
effect evaluated under treatment uses mediator slope b+k. -/
theorem interactingPaths (a b k m0 m1 : ℝ) :
    let y := fun (d m : ℝ) => a*d + b*m + k*d*m
    y 1 m1-y 1 m0 = (b+k)*(m1-m0) ∧
    y 1 m0-y 0 m0 = a+k*m0 ∧
    y 1 m1-y 0 m0 = (b+k)*(m1-m0)+(a+k*m0) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Finite mediator mediation formula within a baseline stratum. Cross-world
mean independence is expressed for each indicator of M(w*) and Y(w,m).
Mediator consistency and outcome exchangeability are needed separately to
interpret the two marginal quantities as observed-data regressions. -/
theorem nestedMean {I M : Type*} [Fintype I] [Fintype M] [DecidableEq M]
    (w : I → ℝ) (mediator : I → M) (y : I → M → ℝ)
    (cross : ∀ m, (∑ i, if mediator i = m then w i*y i m else 0) =
      (∑ i, if mediator i = m then w i else 0)*(∑ i, w i*y i m)) :
    (∑ i, w i*y i (mediator i)) =
      ∑ m, (∑ i, if mediator i = m then w i else 0)*(∑ i, w i*y i m) := by
  simp_rw [← cross]
  rw [Finset.sum_comm]
  simp

open MeasureTheory

/-- Equations 11–12 after conditioning on baseline covariates. a*m is the
true joint assignment probability for one controlled intervention. The
working denominator is the product of its two fitted probabilities. -/
theorem controlledAugmentation {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (a m aw mw q y : X → ℝ)
    (valid : ∀ᵐ x ∂μ, 0 < aw x * mw x ∧
      (q x = y x ∨ aw x * mw x = a x * m x)) :
    (∫ x, q x + (a x*m x)/(aw x*mw x)*(y x-q x) ∂μ) = ∫ x, y x ∂μ := by
  apply integral_congr_ae
  filter_upwards [valid] with x hx
  rcases hx with ⟨pos,h | h⟩
  · simp [h]
  · rw [← h, div_self pos.ne']
    ring

/-- With a binary mediator, the standardized indirect contrast in each
stratum factors into the change in mediator probability and the effect of
the mediator under treatment. Opposite signs imply a nonpositive average. -/
theorem binaryIndirect {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p₀ p₁ y₀ y₁ : X → ℝ)
    (order : ∀ᵐ x ∂μ, p₀ x ≤ p₁ x ∧ y₁ x ≤ y₀ x) :
    let indirect := ∫ x, (p₁ x*y₁ x+(1-p₁ x)*y₀ x) -
      (p₀ x*y₁ x+(1-p₀ x)*y₀ x) ∂μ;
    indirect = (∫ x, (p₁ x-p₀ x)*(y₁ x-y₀ x) ∂μ) ∧ indirect ≤ 0 := by
  dsimp only
  have eq := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall
    (fun x => show (p₁ x*y₁ x+(1-p₁ x)*y₀ x) - (p₀ x*y₁ x+(1-p₀ x)*y₀ x)
      = (p₁ x-p₀ x)*(y₁ x-y₀ x) by ring))
  refine ⟨eq, eq.trans_le (integral_nonpos_of_ae ?_)⟩
  filter_upwards [order] with x hx
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2)

/-- For binary Z and M, replacing the conditional mediator draw by its
marginal draw removes a covariance. It is nonzero only if Z varies,
changes mediator probability, and modifies the mediator's outcome effect. -/
theorem binaryConfounderGap (z p₀ p₁ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ) :
    let mix := fun (p lo hi : ℝ) => (1-p)*lo+p*hi;
    let p := mix z p₀ p₁;
    mix z (mix p₀ y₀₀ y₀₁) (mix p₁ y₁₀ y₁₁) -
      mix z (mix p y₀₀ y₀₁) (mix p y₁₀ y₁₁) =
    z*(1-z)*(p₁-p₀)*((y₁₁-y₁₀)-(y₀₁-y₀₀)) := by
  dsimp
  ring

/-- Equations 1–2, with centered observations. The treatment score
from the joint outcome fit and the mediator regression score imply the
reduced-form slope identity without any causal assumptions. -/
theorem fittedPathSum {I : Type*} [Fintype I] (x m y : I → ℝ) (a b c : ℝ)
    (variation : (∑ i, x i ^ 2) ≠ 0)
    (outcomeScore : ∑ i, x i * (y i - a*x i - b*m i) = 0)
    (mediatorScore : ∑ i, x i * (m i - c*x i) = 0) :
    (∑ i, x i*y i)/(∑ i, x i^2) = a+b*c := by
  have outcomeTerm (i : I) : x i * (y i - a*x i - b*m i) =
      x i*y i - a*x i^2 - b*(x i*m i) := by ring
  have mediatorTerm (i : I) : x i * (m i - c*x i) =
      x i*m i - c*x i^2 := by ring
  simp only [outcomeTerm, Finset.sum_sub_distrib, ← Finset.mul_sum] at outcomeScore
  simp only [mediatorTerm, Finset.sum_sub_distrib, ← Finset.mul_sum] at mediatorScore
  apply (div_eq_iff variation).2
  linear_combination outcomeScore + b * mediatorScore

/-- Two structural path models yield identical observed mediators and
outcomes when mediator and outcome disturbances can be correlated.
Shifting the mediator slope transfers effect between paths. -/
theorem observationalPathEquivalence (a b c k x u v : ℝ) :
    let m := c*x+u
    ((a-k*c)*x+(b+k)*m+(v-k*u) = a*x+b*m+v) ∧
    ((a-k*c)+(b+k)*c = a+b*c) ∧
    ((b+k)*c-b*c = k*c) := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Equation 9 at fixed baseline covariates. W and M are the indicators
of the chosen treatment and mediator levels. Only their joint cell needs
outcome consistency. The two assignment probabilities are sequential. -/
theorem controlledCellIPW {I : Type*} [Fintype I]
    (p W M observed potential : I → ℝ) (a m : ℝ) (ha : 0 < a) (hm : 0 < m)
    (consistent : ∀ i, W i * M i * observed i = W i * M i * potential i)
    (treatment : ∑ i, p i * W i * potential i = a * ∑ i, p i * potential i)
    (mediator : ∑ i, p i * (W i * M i * potential i) =
      m * ∑ i, p i * W i * potential i) :
    (∑ i, p i * (W i * M i * observed i) / (a*m)) = ∑ i, p i * potential i := by
  rw [← Finset.sum_div]
  simp_rw [consistent]
  rw [mediator, treatment]
  field_simp [ha.ne', hm.ne'] <;> ring

/-- For any finite mediator, the own-minus-randomized mean is a sum
of within-stratum associations between category membership and response.
Each centered indicator is multiplied by the corresponding potential outcome. -/
theorem categoricalMediatorGap {I M : Type*} [Fintype I] [Fintype M] [DecidableEq M]
    (w : I → ℝ) (m : I → M) (y : I → M → ℝ) :
    let p := fun k => ∑ i, w i * (if m i = k then 1 else 0 : ℝ)
    (∑ i, w i * y i (m i)) - (∑ k, p k * ∑ i, w i * y i k) =
      ∑ k, ∑ i, w i * ((if m i = k then 1 else 0) - p k) * y i k := by
  intro p
  have own : (∑ i, w i * y i (m i)) =
      ∑ k, ∑ i, (if m i = k then w i * y i k else 0) := by
    rw [Finset.sum_comm]
    simp
  rw [own, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

end CausalEconometrics.Mediation
