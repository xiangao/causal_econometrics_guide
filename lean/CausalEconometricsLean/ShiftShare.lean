import CausalEconometricsLean.Matching

namespace CausalEconometrics.ShiftShare

/-- Share-weighted regional moments aggregate equivalently at shock level.
The regional variable can be a residualized outcome or treatment. -/
theorem shockMoment {L K : Type*} [Fintype L] [Fintype K]
    (s : L → K → ℝ) (g : K → ℝ) (v : L → ℝ) :
    (∑ l, (∑ k, s l k * g k) * v l) =
      ∑ k, g k * ∑ l, s l k * v l := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- The sum of reduced-form contributions is defined for a relevant
aggregate instrument, even when an individual share has no first stage. -/
theorem reducedFormContributions {K : Type*} [Fintype K] (g r f : K → ℝ)
    (relevance : (∑ k, g k*f k) ≠ 0) :
    (∑ k, g k*f k / (∑ j, g j*f j)) = 1 ∧
    (∑ k, g k*r k / (∑ j, g j*f j)) = (∑ k, g k*r k)/(∑ k, g k*f k) := by
  simp only [← Finset.sum_div, div_self relevance, and_self]

/-- Equations 3 and 6 for individually relevant shares. -/
theorem rotemberg {K : Type*} [Fintype K] (g r f : K → ℝ)
    (hf : ∀ k, f k ≠ 0) (relevance : (∑ k, g k*f k) ≠ 0) :
    (∑ k, (g k*f k/(∑ j, g j*f j))*(r k/f k)) =
      (∑ k, g k*r k)/(∑ j, g j*f j) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [hf k, relevance]
  ring

open MeasureTheory ProbabilityTheory

/-- Conditional on fixed regional exposures and residuals, independent
shocks contribute their variances times squared aggregate loadings.
Regions exposed to the same shock enter its loading before squaring. -/
theorem shockScoreVariance {L K Ω : Type*} [Fintype L] [Fintype K]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : L → K → ℝ) (v : L → ℝ) (g : K → Ω → ℝ)
    (mom : ∀ k, MemLp (g k) 2 μ)
    (ind : Pairwise (fun i j => IndepFun (g i) (g j) μ)) :
    variance (fun ω => ∑ l, (∑ k, s l k*g k ω)*v l) μ =
      ∑ k, (∑ l, s l k*v l)^2 * variance (g k) μ := by
  let load := fun k => ∑ l, s l k*v l
  have same : (fun ω => ∑ l, (∑ k, s l k*g k ω)*v l) = ∑ k, load k • g k := by
    funext ω
    rw [shockMoment]
    simp [Finset.sum_apply, load, mul_comm]
  have pair : Pairwise (fun i j => IndepFun (load i • g i) (load j • g j) μ) := by
    intro i j hij
    exact (ind hij).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  rw [same, IndepFun.variance_sum (fun k _ => (mom k).const_smul (load k))
    (fun _ _ _ _ hij => pair hij)]
  simp only [variance_smul, load]

/-- The inference discussion compares the shock-design variance with a
calculation retaining only the regional diagonal. Each omitted region
pair contributes its loading product times the variance of its shock. -/
theorem regionalDiagonalGap {L K : Type*} [Fintype L] [Fintype K] [DecidableEq L]
    (loading : K → L → ℝ) (shockVar : K → ℝ) :
    (∑ k, shockVar k * (∑ l, loading k l)^2) -
      (∑ k, shockVar k * ∑ l, (loading k l)^2) =
    ∑ k, shockVar k * ∑ l, ∑ j ∈ Finset.univ.erase l, loading k l * loading k j := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub]
  congr 1
  simpa using CausalEconometrics.Matching.subclassVarianceDifference
    (fun (_ : Unit) l => loading k l)

/-- Dropping one industry's contribution from both IV moments with the
other shares fixed. This form also allows a zero industry first stage. -/
theorem omittedIndustryGap (reduced stage partReduced partStage : ℝ)
    (full : stage ≠ 0) (remain : stage - partStage ≠ 0) :
    reduced/stage - (reduced-partReduced)/(stage-partStage) =
      (partReduced - (reduced/stage)*partStage)/(stage-partStage) := by
  field_simp [full, remain]
  ring

/-- With a defined industry IV slope, deletion depends on both the weight
and the industry's deviation from the full slope. -/
theorem omittedIndustryWeight (reduced stage partReduced partStage : ℝ)
    (full : stage ≠ 0) (remain : stage - partStage ≠ 0) (part : partStage ≠ 0) :
    let w := partStage/stage
    reduced/stage - (reduced-partReduced)/(stage-partStage) =
      w/(1-w)*(partReduced/partStage-reduced/stage) := by
  intro w
  dsimp [w]
  rw [show 1-partStage/stage = (stage-partStage)/stage by
    field_simp [full]]
  field_simp [full, remain, part]
  ring

/-- In a row initially summing to one, change the first share by d before
normalizing. Omitting its shock leaves the other industries rescaled. -/
theorem renormalizedShareChange {K : Type*} [Fintype K]
    (other shock : K → ℝ) (first g d : ℝ) (den : 1 + d ≠ 0) :
    let rest := ∑ k, other k * shock k
    let original := first * g + rest
    let omitted := ∑ k, (other k / (1 + d)) * shock k
    ((first + d) / (1 + d) * g + omitted - original =
      d * (g - original) / (1 + d)) ∧ omitted = rest / (1 + d) := by
  dsimp only
  have h : (∑ k, other k / (1 + d) * shock k) =
      (∑ k, other k * shock k) / (1 + d) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  exact ⟨by field_simp [den]; ring, rfl⟩

/-- Sharp endpoints for a signed Rotemberg average over a common box of
industry estimates, conditional on the weights. -/
theorem signedSlopeRange {I : Type*} [Fintype I] (w : I → ℝ) (lo hi : ℝ)
    (unit : ∑ i, w i = 1) (ordered : lo ≤ hi) :
    let negMass := ∑ i, max (-w i) 0
    let avg := fun (s : I → ℝ) => ∑ i, w i * s i
    (∀ s : I → ℝ, (∀ i, s i ∈ Set.Icc lo hi) →
      avg s ∈ Set.Icc (lo-negMass*(hi-lo)) (hi+negMass*(hi-lo))) ∧
    (∃ s : I → ℝ, (∀ i, s i ∈ Set.Icc lo hi) ∧ avg s = lo-negMass*(hi-lo)) ∧
    (∃ s : I → ℝ, (∀ i, s i ∈ Set.Icc lo hi) ∧ avg s = hi+negMass*(hi-lo)) := by
  intro negMass avg
  let low := fun i => if w i < 0 then hi else lo
  let high := fun i => if w i < 0 then lo else hi
  have endpoints (i) : w i * low i = w i*lo - max (-w i) 0*(hi-lo) ∧
      w i * high i = w i*hi + max (-w i) 0*(hi-lo) := by
    by_cases h : w i < 0
    · constructor <;> simp [low, high, h, max_eq_left (neg_nonneg.mpr h.le)] <;> ring
    · simp [low, high, h, max_eq_right (neg_nonpos.mpr (le_of_not_gt h))]
  have a : avg low = lo-negMass*(hi-lo) := by
    dsimp [avg]; simp_rw [(endpoints _).1]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, unit, one_mul]
  have b : avg high = hi+negMass*(hi-lo) := by
    dsimp [avg]; simp_rw [(endpoints _).2]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, unit, one_mul]
  rw [← a, ← b]
  refine ⟨?_,⟨low,fun i => ?_,rfl⟩,⟨high,fun i => ?_,rfl⟩⟩
  · intro s bounds
    constructor <;> apply Finset.sum_le_sum <;> intro i _
    · by_cases h : w i < 0 <;> simp [low,h]
      · exact (bounds i).2
      · exact mul_le_mul_of_nonneg_left (bounds i).1 (le_of_not_gt h)
    · by_cases h : w i < 0 <;> simp [high,h]
      · exact (bounds i).1
      · exact mul_le_mul_of_nonneg_left (bounds i).2 (le_of_not_gt h)
  · by_cases h : w i < 0 <;> simp [low,h,ordered]
  · by_cases h : w i < 0 <;> simp [high,h,ordered]

/-- When the shares sum to a constant, their centered first-stage and
reduced-form moments sum to zero. Recentring shocks preserves the IV
ratio but reallocates industry weights. -/
theorem commonShockShift {K : Type*} [Fintype K] (g f r : K → ℝ) (c : ℝ)
    (fs : ∑ k, f k = 0) (rf : ∑ k, r k = 0) :
    let shifted := fun (v : K → ℝ) => ∑ k, (g k-c)*v k
    let original := fun (v : K → ℝ) => ∑ k, g k*v k
    shifted r / shifted f = original r / original f ∧
      ∀ k, (g k-c)*f k / shifted f - g k*f k / original f = -c*f k/original f := by
  intro shifted original
  have same (v : K → ℝ) (h : ∑ k, v k = 0) : shifted v = original v := by
    dsimp [shifted,original]
    simp_rw [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,h,mul_zero,sub_zero]
  rw [same f fs,same r rf]
  exact ⟨rfl,fun k => by ring⟩

end CausalEconometrics.ShiftShare
