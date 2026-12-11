import Mathlib

namespace CausalEconometrics.BayesianEffects

/-- Posterior averaging and standardization to observed covariates commute
for a matrix of joint effect draws. -/
theorem posteriorMean {S X : Type*} [Fintype S] [Fintype X]
    (p : S → ℝ) (w : X → ℝ) (tau : S → X → ℝ) :
    (∑ s, p s * ∑ x, w x * tau s x) = ∑ x, w x * ∑ s, p s * tau s x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- The squared deviations of the draw-wise ATE aggregate every pair of
profile-specific deviations from their posterior means, preserving dependence.
For R's sample variance take p = 1/(number of draws - 1) after centering. -/
theorem posteriorVariance {S X : Type*} [Fintype S] [Fintype X]
    (p : S → ℝ) (w : X → ℝ) (dev : S → X → ℝ) :
    (∑ s, p s * (∑ x, w x * dev s x)^2) =
      ∑ x, ∑ y, w x * w y * ∑ s, p s * (dev s x * dev s y) := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem bcfContrast (baseline effect : ℝ) :
    (baseline + effect*1) - (baseline + effect*0) = effect := by ring

open MeasureTheory ProbabilityTheory

/-- At any fixed profile, reversing the sign of the treated innovation
leaves its Gaussian marginal law unchanged. Control is identical in both
models; the individual gain changes from a constant to a random variable. -/
theorem individualGainCouplings (base tau : ℝ) :
    let noise := gaussianReal 0 1
    (noise.map (fun z => base + tau - z) = noise.map (fun z => base + tau + z)) ∧
    (∀ z : ℝ, (base + tau + z) - (base + z) = tau) ∧
    (noise.map (fun z => (base + tau - z) - (base + z)) = gaussianReal tau 4) := by
  dsimp only
  have neg : (gaussianReal 0 1).map (fun z : ℝ => -z) = gaussianReal 0 1 := by
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
  constructor
  · change (gaussianReal 0 1).map ((fun z : ℝ => base+tau+z) ∘ (fun z : ℝ => -z)) = _
    rw [← Measure.map_map (by fun_prop) measurable_neg, neg]
  constructor
  · intro z; ring
  · have eq : (fun z : ℝ => (base+tau-z)-(base+z)) =
        (fun z : ℝ => tau+z) ∘ (fun z : ℝ => (-2)*z) := by funext z; dsimp; ring
    rw [eq, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    norm_num
    congr 1

/-- Linear analogue of regularization-induced confounding in Chapter 11.
For centered predictors, d and x are treatment and prognostic sums of
squares, c their cross product. Penalizing only the prognostic slope
changes the treatment slope even with noiseless outcome moments. -/
theorem prognosticShrinkage (d x c penalty beta tau fittedBeta fittedTau : ℝ)
    (rank : d*(x+penalty)-c^2 ≠ 0)
    (treatment : d*fittedTau+c*fittedBeta = d*tau+c*beta)
    (prognostic : c*fittedTau+(x+penalty)*fittedBeta = c*tau+x*beta) :
    fittedTau-tau = c*penalty*beta/(d*(x+penalty)-c^2) := by
  apply (eq_div_iff rank).mpr
  linear_combination (x+penalty)*treatment - c*prognostic

/-- Calibration of simultaneous posterior intervals on a finite profile
grid. A draw is covered everywhere precisely when its largest absolute
standardized deviation is below the common cutoff (including equality). -/
theorem simultaneousProfileBand {X : Type*} [Fintype X] [Nonempty X]
    (draw center scale : X → ℝ) (positive : ∀ x, 0 < scale x) (c : ℝ) :
    (∀ x, draw x ∈ Set.Icc (center x-c*scale x) (center x+c*scale x)) ↔
      Finset.univ.sup' Finset.univ_nonempty (fun x => |draw x-center x|/scale x) ≤ c := by
  rw [Finset.sup'_le_iff]
  constructor
  · intro h x _
    obtain ⟨lo,hi⟩ := h x
    apply (div_le_iff₀ (positive x)).mpr
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h x
    obtain ⟨lo,hi⟩ := abs_le.mp ((div_le_iff₀ (positive x)).mp (h x (Finset.mem_univ x)))
    exact ⟨by linarith,by linarith⟩

/-- Profile-averaged squared error across joint posterior draws splits into
posterior dispersion and the squared error of the posterior mean surface. -/
theorem posteriorSurfaceError {S X : Type*} [Fintype S] [Fintype X]
    (p : S → ℝ) (w : X → ℝ) (draw : S → X → ℝ) (truth : X → ℝ)
    (mass : ∑ s, p s = 1) :
    let m := fun x => ∑ s, p s * draw s x
    (∑ x, w x * ∑ s, p s * (draw s x - truth x)^2) =
      (∑ x, w x * ∑ s, p s * (draw s x - m x)^2) +
      ∑ x, w x * (m x - truth x)^2 := by
  intro m
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_add]
  congr 1
  have centered : ∑ s, p s*(draw s x - m x) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mass, one_mul, m, sub_self]
  have expand (s) : p s*(draw s x-truth x)^2 =
      p s*(draw s x-m x)^2 + p s*(draw s x-m x)*(2*(m x-truth x)) +
      p s*(m x-truth x)^2 := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul, mass, centered,
    zero_mul, one_mul, add_zero]

/-- Permuting control predictions preserves their marginal posterior
but changes the squared contrast sum through its cross product alone.
The inputs can be centered within arm to obtain the variance identity. -/
theorem posteriorDrawPairing {S : Type*} [Fintype S]
    (treated control : S → ℝ) (perm : Equiv.Perm S) :
    (∑ s, (treated s - control (perm s))^2) -
        (∑ s, (treated s - control s)^2) =
      2 * (∑ s, treated s * (control s - control (perm s))) := by
  have marginal := Equiv.sum_comp perm (fun s => (control s)^2)
  have expand : ∀ s, (treated s - control (perm s))^2 -
      (treated s - control s)^2 =
      2 * (treated s * (control s - control (perm s))) +
        ((control (perm s))^2 - (control s)^2) := by intro s; ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, marginal, sub_self,
      add_zero, Finset.mul_sum]

/-- Within each posterior draw, retargeting to treated profiles changes
the standardized effect by its covariance with treatment divided by the treated share. -/
theorem posteriorTreatedProfileGap {I : Type*} [Fintype I]
    (mass treated effect : I → ℝ) (unit : ∑ i, mass i = 1)
    (positive : 0 < ∑ i, mass i * treated i) :
    let share := ∑ i, mass i * treated i
    let avg := ∑ i, mass i * effect i
    (∑ i, mass i * treated i * effect i) / share - avg =
      (∑ i, mass i * (treated i-share) * (effect i-avg)) / share := by
  intro share avg
  have expand (i) : mass i * (treated i-share) * (effect i-avg) =
      mass i * treated i * effect i - avg*(mass i * treated i) -
      share*(mass i * effect i) + (avg*share)*mass i := by ring
  simp_rw [expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, unit, mul_one]
  change _ = (_ - avg*share - share*avg + avg*share)/share
  field_simp [show share ≠ 0 from positive.ne']
  ring

end CausalEconometrics.BayesianEffects
namespace CausalEconometrics.BayesianEffects
/-- Within one posterior draw, the variance of the two group means
equals the product of their shares times the squared group contrast. -/
theorem groupContrastVariation (share high low : ℝ) :
    let center := share*high+(1-share)*low
    share*(high-center)^2+(1-share)*(low-center)^2 =
      share*(1-share)*(high-low)^2 := by
  dsimp
  ring

/-- Draw-wise total profile variance equals the average within-group
variance plus the variance explained by the high/low split. -/
theorem profileVarianceSplit {I : Type*} [Fintype I] (wH wL effect : I → ℝ)
    (p high low : ℝ) (massH : ∑ i : I, wH i = p) (massL : ∑ i : I, wL i = 1-p)
    (centerH : ∑ i : I, wH i*(effect i-high) = 0)
    (centerL : ∑ i : I, wL i*(effect i-low) = 0) :
    let avg := p*high+(1-p)*low
    (∑ i : I, (wH i+wL i)*(effect i-avg)^2) =
      (∑ i : I, (wH i*(effect i-high)^2+wL i*(effect i-low)^2)) + p*(1-p)*(high-low)^2 := by
  intro avg
  have split (w : I → ℝ) (m : ℝ) (cent : ∑ i : I, w i*(effect i-m) = 0) :
      (∑ i : I, w i*(effect i-avg)^2) =
      (∑ i : I, w i*(effect i-m)^2) + (∑ i : I, w i)*(m-avg)^2 := by
    have term (i) : w i*(effect i-avg)^2 = w i*(effect i-m)^2 +
        (w i*(effect i-m))*(2*(m-avg)) + w i*(m-avg)^2 := by ring
    simp_rw [term, Finset.sum_add_distrib, ← Finset.sum_mul, cent, zero_mul, add_zero]
  simp_rw [add_mul, Finset.sum_add_distrib, split _ high centerH, split _ low centerL,
    massH, massL]
  dsimp [avg]
  ring

/-- Averaging between-group variation over posterior draws includes
posterior uncertainty in the group contrast itself. -/
theorem posteriorGroupVariation {S : Type*} [Fintype S] (w gap : S → ℝ)
    (unit : ∑ s, w s = 1) (p : ℝ) :
    let avg := ∑ s, w s * gap s
    (∑ s, w s * (p*(1-p)*(gap s)^2)) =
      p*(1-p)*avg^2 + p*(1-p)*∑ s, w s*(gap s-avg)^2 := by
  intro avg
  have cell (s) : w s*(gap s-avg)^2 =
      w s*(gap s)^2 - 2*(w s*gap s)*avg + w s*avg^2 := by ring
  simp_rw [cell,show ∀ s, w s*(p*(1-p)*gap s^2) = p*(1-p)*(w s*gap s^2) by intro;ring]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.mul_sum,unit]
  dsimp [avg]
  ring

end CausalEconometrics.BayesianEffects
