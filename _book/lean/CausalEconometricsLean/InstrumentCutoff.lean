import Mathlib

namespace CausalEconometrics.InstrumentCutoff
open Filter Set
open scoped Topology

/-- Equations 9–10. The sharp assignment rule selects different potential
outcome means on opposite sides of the cutoff. -/
theorem sharpLimits (c : ℝ) (m0 m1 : ℝ → ℝ)
    (h0 : ContinuousAt m0 c) (h1 : ContinuousAt m1 c) :
    let obs := fun x => if c < x then m1 x else m0 x
    Tendsto obs (𝓝[>] c) (𝓝 (m1 c)) ∧ Tendsto obs (𝓝[<] c) (𝓝 (m0 c)) := by
  intro obs
  constructor
  · apply h1.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [obs, (show c < x from hx)]
  · apply h0.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [obs, not_lt.mpr (le_of_lt (show x < c from hx))]

/-- Conditional contribution to the residualized IV numerator. The second
term gives the discrepancy from using the true instrument propensity. -/
theorem residualMoment (p fitted y1 y0 : ℝ) :
    p*(1-fitted)*y1 + (1-p)*(0-fitted)*y0 =
    p*(1-p)*(y1-y0) + (p-fitted)*(p*y1+(1-p)*y0) := by ring

/-- Equation 8. Correct inverse instrument weights recover the unscaled
offer-group mean contrast within each covariate stratum. -/
theorem inverseMoment (p y1 y0 : ℝ) (h : 0 < p) (hh : p < 1) :
    p*(1/p)*y1 - (1-p)*(1/(1-p))*y0 = y1-y0 := by
  field_simp [ne_of_gt h, ne_of_gt (sub_pos.mpr hh)]

/-- Equation 11. The left-side conditional means extend continuously to c.
Under exclusion and monotonicity, assigning eligibility adds the complier
share to uptake and that share times the complier mean gain to outcome.
Continuity of those components identifies the limit along shrinking windows. -/
theorem fuzzyLocalWald (c : ℝ) (y₀ w₀ share gain : ℝ → ℝ)
    (hy : ContinuousAt y₀ c) (hw : ContinuousAt w₀ c)
    (hs : ContinuousAt share c) (hg : ContinuousAt gain c) (relevant : 0 < share c) :
    Tendsto (fun h => ((y₀ (c+h) + share (c+h)*gain (c+h)) - y₀ (c-h)) /
      ((w₀ (c+h) + share (c+h)) - w₀ (c-h))) (𝓝[>] 0) (𝓝 (gain c)) := by
  have plus : Tendsto (fun h : ℝ => c+h) (𝓝[>] 0) (𝓝 c) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun h : ℝ => c+h)).continuousAt
      (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  have minus : Tendsto (fun h : ℝ => c-h) (𝓝[>] 0) (𝓝 c) := by
    simpa using (continuous_const.sub continuous_id : Continuous (fun h : ℝ => c-h)).continuousAt
      (x := 0) |>.continuousWithinAt (s := Ioi 0) |>.tendsto
  have numerator := ((hy.tendsto.comp plus).add ((hs.tendsto.comp plus).mul
    (hg.tendsto.comp plus))).sub (hy.tendsto.comp minus)
  have denominator := ((hw.tendsto.comp plus).add (hs.tendsto.comp plus)).sub (hw.tendsto.comp minus)
  simpa [Function.comp_def, relevant.ne'] using numerator.div denominator (by simpa using relevant.ne')

/-- When the running variable has a support gap, continuous potential
outcome regressions can match at every observed score and still take
different values at the cutoff. A triangular perturbation is zero on
the observed support, including the nearest mass points. -/
theorem discreteCutoffGap (support : Set ℝ) (c h shift : ℝ) (width : 0 < h)
    (gap : ∀ x ∈ support, h ≤ |x-c|) (m : ℝ → ℝ) (hm : Continuous m) :
    ∃ alt : ℝ → ℝ, Continuous alt ∧ Set.EqOn alt m support ∧ alt c = m c + shift := by
  let alt := fun x => m x + shift * max 0 (1 - |x-c|/h)
  refine ⟨alt, ?_, ?_, ?_⟩
  · dsimp [alt]; fun_prop
  · intro x hx
    have far : 1 ≤ |x-c|/h := (one_le_div width).2 (gap x hx)
    simp [alt, max_eq_left (sub_nonpos.mpr far)]
  · simp [alt]

/-- At scores separated by a fixed distance, affine background trends
add to both observed jumps. The Wald discrepancy isolates the mismatch
between the outcome trend and the treatment trend times the causal effect. -/
theorem adjacentWaldDrift (dist stage effect outcomeSlope uptakeSlope : ℝ)
    (relevant : stage + dist*uptakeSlope ≠ 0) :
    (stage*effect + dist*outcomeSlope)/(stage + dist*uptakeSlope) - effect =
      dist*(outcomeSlope-effect*uptakeSlope)/(stage + dist*uptakeSlope) := by
  field_simp [relevant]
  ring

/-- An observed first-stage difference bounds the eligibility jump if a
bound on the background uptake slope is supplied. -/
theorem adjacentStageInterval (observed jump dist slope bound : ℝ)
    (spacing : 0 < dist) (decomp : observed = jump + dist*slope) :
    |slope| ≤ bound ↔ jump ∈ Set.Icc (observed-dist*bound) (observed+dist*bound) := by
  rw [decomp, abs_le]
  change _ ↔ _ ≤ _ ∧ _ ≤ _
  constructor
  · rintro ⟨hl,hu⟩
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl spacing.le,
      mul_le_mul_of_nonneg_left hu spacing.le]
  · rintro ⟨hl,hu⟩
    constructor <;> apply (le_of_mul_le_mul_left _ spacing) <;> linarith

/-- In the rich-covariates discussion, average over the distribution of X
among compliers. The difference between PLIV and LATE is the covariance
of the conditional effect and instrument variance divided by mean variance. -/
theorem richPlivGap {X : Type*} [Fintype X] (q v effect : X → ℝ)
    (normalized : ∑ x, q x = 1) (relevant : ∑ x, q x * v x ≠ 0) :
    let late := ∑ x, q x * effect x
    let meanV := ∑ x, q x * v x
    (∑ x, q x * v x * effect x) / meanV - late =
      (∑ x, q x * (v x - meanV) * (effect x - late)) / meanV := by
  intro late meanV
  have expand (x : X) : q x * (v x - meanV) * (effect x - late) =
      q x * v x * effect x - q x * v x * late -
      q x * effect x * meanV + q x * (meanV * late) := by ring
  simp_rw [expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    normalized, one_mul]
  change _ = (_ - meanV * late - late * meanV + meanV * late) / meanV
  have h : meanV ≠ 0 := relevant
  field_simp [h]
  ring

/-- Sharp feasible defier shares given only the two potential uptake
marginals in a covariate stratum. The witnesses are always-takers,
compliers and never-takers, in that order. -/
theorem defierShareRange (p₀ p₁ d : ℝ) :
    (∃ a c n : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ 0 ≤ n ∧ 0 ≤ d ∧
      a+d = p₀ ∧ a+c = p₁ ∧ a+c+d+n = 1) ↔
    max 0 (p₀-p₁) ≤ d ∧ d ≤ min p₀ (1-p₁) := by
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨a, c, n, ha, hc, hn, hd, h₀, h₁, hsum⟩
    exact ⟨⟨hd, by linarith⟩, by constructor <;> linarith⟩
  · rintro ⟨⟨hd, hdiff⟩, h₀, h₁⟩
    exact ⟨p₀-d, p₁-p₀+d, 1-p₁-d, by linarith, by linarith,
      by linarith, hd, by ring, by ring, by ring⟩

/-- Two excluded instruments distinguish the treatment level and slope
if their two reduced-form moment equations have nonzero determinant. -/
theorem twoInstrumentContrastUnique (a b c d x y u v : ℝ)
    (rank : a*d-b*c ≠ 0) (first : a*x+b*y = a*u+b*v)
    (second : c*x+d*y = c*u+d*v) : x = u ∧ y = v := by
  have h₁ : (a*d-b*c)*(x-u) = 0 := by
    linear_combination d*first-b*second
  have h₂ : (a*d-b*c)*(y-v) = 0 := by
    linear_combination a*second-c*first
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left rank),
    sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left rank)⟩

/-- The AR residual moment at a proposed level and slope equals the two
first-stage moments times the corresponding coefficient discrepancies,
assuming instrument orthogonality at the true coefficients. All variables
are understood after partialling out the exogenous controls. -/
theorem cutoffARResidualMoment {I : Type*} [Fintype I]
    (z y d interaction : I → ℝ) (level slope nullLevel nullSlope : ℝ)
    (orthogonal : ∑ i, z i*(y i-level*d i-slope*interaction i) = 0) :
    (∑ i, z i*(y i-nullLevel*d i-nullSlope*interaction i)) =
      (level-nullLevel)*(∑ i, z i*d i) +
      (slope-nullSlope)*(∑ i, z i*interaction i) := by
  have expand i : z i*(y i-nullLevel*d i-nullSlope*interaction i) =
      z i*(y i-level*d i-slope*interaction i) +
      (level-nullLevel)*(z i*d i) + (slope-nullSlope)*(z i*interaction i) := by ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.mul_sum, orthogonal, zero_add]

/-- In centered data let h be fitted treatment, v its first-stage residual,
and r the augmented regression residual. Its treatment coefficient equals
the second-stage slope on h whenever fitted treatment varies. -/
theorem controlFunctionSlope {I : Type*} [Fintype I]
    (h v r y : I → ℝ) (beta rho : ℝ)
    (fit : ∀ i, y i = beta * (h i + v i) + rho * v i + r i)
    (first : ∑ i, h i * v i = 0)
    (treatment : ∑ i, (h i + v i) * r i = 0)
    (residual : ∑ i, v i * r i = 0)
    (variation : ∑ i, h i ^ 2 ≠ 0) :
    (∑ i, h i * y i) / (∑ i, h i ^ 2) = beta := by
  simp_rw [add_mul, Finset.sum_add_distrib, residual, add_zero] at treatment
  have term (i : I) : h i * y i =
      beta * h i ^ 2 + (beta + rho) * (h i * v i) + h i * r i := by
    rw [fit]; ring
  apply (div_eq_iff variation).2
  simp_rw [term, Finset.sum_add_distrib, ← Finset.mul_sum, first, treatment]
  ring

/-- At the correctly residualized IV slope, the change in the Wald ratio
from using a working instrument propensity is the residual moment error
divided by the working first stage. -/
theorem projectedIVGap {I : Type*} [Fintype I]
    (mass p q y₁ y₀ d₁ d₀ : I → ℝ) (β : ℝ) :
    let moment := fun (fit hi lo : I → ℝ) =>
      ∑ i, mass i * (p i*(1-fit i)*hi i + (1-p i)*(0-fit i)*lo i)
    let err := fun i => p i*(y₁ i-β*d₁ i) + (1-p i)*(y₀ i-β*d₀ i)
    moment p y₁ y₀ = β * moment p d₁ d₀ → moment q d₁ d₀ ≠ 0 →
      moment q y₁ y₀ / moment q d₁ d₀ - β =
        (∑ i, mass i*(p i-q i)*err i)/moment q d₁ d₀ := by
  intro moment err oracle stage
  rw [div_sub' stage, div_left_inj' stage]
  dsimp [moment] at oracle ⊢
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have zero := sub_eq_zero.mpr oracle
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at zero
  conv_rhs => rw [← zero_add (∑ i, mass i*(p i-q i)*err i)]; lhs; rw [← zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [err]
  ring

/-- The Wald departure from the complier effect scales with defier share
relative to the net first stage and the difference in stratum effects. -/
theorem defierWaldSensitivity (stage d cap complier defier G : ℝ)
    (hs : 0 < stage) (hd : 0 ≤ d) (hc : d ≤ cap) (gap : |complier-defier| ≤ G) :
    let wald := ((stage+d)*complier-d*defier)/stage
    wald-complier = d*(complier-defier)/stage ∧
      |wald-complier| ≤ cap*G/stage := by
  intro wald
  have eqn : wald-complier = d*(complier-defier)/stage := by
    dsimp [wald]
    field_simp
    ring
  refine ⟨eqn,?_⟩
  rw [eqn,abs_div,abs_mul,abs_of_nonneg hd,abs_of_pos hs]
  exact div_le_div_of_nonneg_right (mul_le_mul hc gap (abs_nonneg _) (hd.trans hc)) hs.le

/-- Without exclusion, telescope each assignment contrast through its
treatment under assignment one. Under monotonic uptake, only compliers
contribute to the treatment contrast evaluated at assignment zero. -/
theorem directAssignmentWald {I : Type*} [Fintype I] (w : I → ℝ) (d₀ d₁ : I → Bool)
    (y : I → Bool → Bool → ℝ) (mono : ∀ i, d₀ i = true → d₁ i = true) :
    let c := fun i => !d₀ i && d₁ i
    let stage := ∑ i, if c i then w i else 0
    let direct := ∑ i, w i*(y i (d₁ i) true-y i (d₁ i) false)
    let treatment := ∑ i, if c i then w i*(y i true false-y i false false) else 0
    ∀ B : ℝ, 0 < stage → |direct| ≤ B →
      |(∑ i, w i*(y i (d₁ i) true-y i (d₀ i) false))/stage-treatment/stage| ≤ B/stage := by
  intro c stage direct treatment B pos bound
  have cell (i : I) : w i*(y i (d₁ i) true-y i (d₀ i) false) =
      w i*(y i (d₁ i) true-y i (d₁ i) false) +
      (if c i then w i*(y i true false-y i false false) else 0) := by
    cases h : d₀ i <;> cases k : d₁ i <;> simp [c,h,k] <;> first | ring | simp [k] at *
    all_goals have contra := mono i h; simp [k] at contra
  simp_rw [cell]
  rw [Finset.sum_add_distrib]
  change |(direct+treatment)/stage-treatment/stage| ≤ _
  rw [← sub_div,add_sub_cancel_right,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right bound pos.le

end CausalEconometrics.InstrumentCutoff
