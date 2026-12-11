import Mathlib

namespace CausalEconometrics.Sensitivity

/-- Chapter 5, omitted-variable bias. After removing the observed controls,
d and z are treatment and confounder sums of squares and c their cross
product. Removing treatment leaves confounder sum of squares v, outcome
sum of squares y, and outcome-confounder cross product k. The two normal
equations relate the reduced and full treatment slopes and confounder slope. -/
theorem omittedVariableBias (d z c v y k reduced full gamma : ℝ)
    (hd : 0 < d) (hz : 0 < z) (hy : 0 < y) (hv : 0 < v)
    (residual : v = z - c^2/d) (treatment : d*(reduced-full) = c*gamma)
    (confounder : v*gamma = k) :
    let rD := c^2/(d*z)
    let rY := k^2/(v*y)
    (reduced-full)^2 = (y/d) * rD*rY/(1-rD) := by
  dsimp only
  have det : d*z-c^2 = d*v := by
    rw [residual]
    field_simp
    ring
  have den : 1-c^2/(d*z) = v/z := by
    field_simp [hd.ne',hz.ne']
    nlinarith [det]
  have slope : reduced-full = c*gamma/d := by
    apply (eq_div_iff hd.ne').2
    linarith
  rw [slope, ← confounder, den]
  field_simp [hd.ne',hz.ne',hy.ne',hv.ne']
  <;> ring

/-- With unequal partial R-squared values, residualizing the outcome
and treatment changes both sums of squares in the slope variance. -/
theorem benchmarkVariance (y d z v c k df : ℝ) (hy : 0 < y) (hd : 0 < d)
    (hz : 0 < z) (hv : 0 < v) (hf : 1 < df) (rank : c^2 < d*z) :
    let rD := c^2/(d*z)
    let rY := k^2/(v*y)
    ((y-k^2/v)/(df-1))/(d-c^2/z) =
      ((y/df)/d) * ((1-rY)/(1-rD)) * (df/(df-1)) := by
  dsimp only
  have yd : y-k^2/v = y*(1-k^2/(v*y)) := by
    field_simp
    <;> ring
  have dd : d-c^2/z = d*(1-c^2/(d*z)) := by
    field_simp
    <;> ring
  rw [yd,dd]
  have pos : 0 < 1-c^2/(d*z) := sub_pos.mpr ((div_lt_one (mul_pos hd hz)).mpr rank)
  generalize 1-k^2/(v*y) = a
  generalize hb : 1-c^2/(d*z) = b at *
  field_simp [hd.ne',pos.ne', (show df ≠ 0 by linarith), (show df-1 ≠ 0 by linarith)]
  <;> ring

/-- Equal partial R-squared r suffices for a normalized squared bias b
exactly above the positive quadratic root. For explaining the full OLS
coefficient under conventional standard errors, b = t² / residual df. -/
theorem equalStrengthThreshold (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) (hu : r < 1) :
    b ≤ r^2/(1-r) ↔ (Real.sqrt (b^2+4*b)-b)/2 ≤ r := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  have rad : 0 ≤ b^2+4*b := by positivity
  have root := Real.sq_sqrt rad
  have pos := Real.sqrt_nonneg (b^2+4*b)
  constructor
  · intro h
    by_contra! small
    have neg := mul_pos (show 0 < Real.sqrt (b^2+4*b)-(2*r+b) by linarith)
      (show 0 < Real.sqrt (b^2+4*b)+(2*r+b) by linarith)
    nlinarith
  · intro h
    have prod := mul_nonneg (show 0 ≤ 2*r+b-Real.sqrt (b^2+4*b) by linarith)
      (show 0 ≤ 2*r+b+Real.sqrt (b^2+4*b) by linarith)
    nlinarith

/-- The robustness value is the smallest common upper bound on the two
partial R-squares that permits the requested squared bias. -/
theorem robustnessCommonCap (b cap : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ cap) (hu : cap < 1) :
    (∃ d ∈ Set.Icc (0 : ℝ) cap, ∃ y ∈ Set.Icc (0 : ℝ) cap,
      b ≤ d*y/(1-d)) ↔ (Real.sqrt (b^2+4*b)-b)/2 ≤ cap := by
  rw [← equalStrengthThreshold b cap hb hc hu]
  constructor
  · rintro ⟨d,hd,y,hy,h⟩
    have pos : 0 < 1-cap := by linarith
    have den : 1-cap ≤ 1-d := by linarith [hd.2]
    have num : d*y ≤ cap^2 := by
      simpa [sq] using mul_le_mul hd.2 hy.2 hy.1 hc
    exact h.trans ((div_le_div_of_nonneg_left (mul_nonneg hd.1 hy.1) pos den).trans
      (div_le_div_of_nonneg_right num pos.le))
  · intro h
    exact ⟨cap,⟨hc,le_rfl⟩,cap,⟨hc,le_rfl⟩,by simpa [sq] using h⟩

/-- Fix the confounder's treatment partial R-squared. The normalized squared bias
can reach b precisely above this outcome partial R-squared threshold. -/
theorem unequalPartialRSquared (b rD rY : ℝ) (pos : 0 < rD) (lt : rD < 1) :
    b ≤ rD*rY/(1-rD) ↔ b*(1-rD)/rD ≤ rY := by
  rw [le_div_iff₀ (sub_pos.mpr lt), div_le_iff₀ pos, mul_comm rY rD]

/-- An admissible outcome strength exists exactly when the treatment strength
reaches b/(1+b), allowing a perfect residual outcome fit. -/
theorem feasiblePartialRSquared (b rD : ℝ) (hb : 0 < b) (lo : 0 ≤ rD) (lt : rD < 1) :
    (∃ rY ∈ Set.Icc (0 : ℝ) 1, b ≤ rD*rY/(1-rD)) ↔ b/(1+b) ≤ rD := by
  rw [div_le_iff₀ (by linarith : 0 < 1+b)]
  constructor
  · rintro ⟨rY,hr,h⟩
    have bound := (le_div_iff₀ (sub_pos.mpr lt)).mp h
    nlinarith [mul_le_mul_of_nonneg_left hr.2 lo]
  · intro h
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, (le_div_iff₀ (sub_pos.mpr lt)).mpr ?_⟩
    nlinarith

/-- Equal partial R-squared removes the same fraction of residual outcome
and treatment sums of squares. Only the lost residual degree of freedom
changes the conventional OLS variance estimate for the treatment slope. -/
theorem equalStrengthVariance (y d df r : ℝ) (hd : 0 < d) (hf : 1 < df) (hr : r < 1) :
    (y*(1-r)/(df-1))/(d*(1-r)) = ((y/df)/d)*(df/(df-1)) := by
  field_simp [hd.ne', (show df ≠ 0 by linarith), (show df-1 ≠ 0 by linarith),
    (show 1-r ≠ 0 by linarith)]
  <;> ring

/-- For a positive estimate, the lower confidence endpoint first reaches
zero when bias plus the adjusted margin reaches the estimate. In units
of the outcome-to-treatment residual scale, signal and margin are
|t|/sqrt(df) and the critical t divided by sqrt(df-1). -/
theorem equalStrengthLowerEndpoint (signal margin r : ℝ)
    (above : margin ≤ signal) (hr : 0 ≤ r) (hu : r < 1) :
    let b := (signal-margin)^2
    signal - Real.sqrt (r^2/(1-r)) - margin ≤ 0 ↔
      (Real.sqrt (b^2+4*b)-b)/2 ≤ r := by
  dsimp only
  rw [← equalStrengthThreshold _ r (sq_nonneg _) hr hu]
  have nonneg : 0 ≤ r^2/(1-r) := div_nonneg (sq_nonneg _) (by linarith)
  have eq := Real.sq_sqrt nonneg
  have pos := Real.sqrt_nonneg (r^2/(1-r))
  constructor
  · intro h
    nlinarith [mul_nonneg (show 0 ≤ Real.sqrt (r^2/(1-r))-(signal-margin) by linarith)
      (show 0 ≤ Real.sqrt (r^2/(1-r))+(signal-margin) by linarith)]
  · intro h
    by_contra! hbad
    nlinarith [mul_pos (show 0 < signal-margin-Real.sqrt (r^2/(1-r)) by linarith)
      (show 0 < signal-margin+Real.sqrt (r^2/(1-r)) by linarith)]

/-- Holding treatment R-squared fixed, maximize the sum of adverse bias
and the adjusted confidence margin over outcome R-squared. The common
denominator sqrt(1-d) is independent of the optimization. -/
theorem confidenceWorstOutcomeStrength (d k : ℝ) (hd : 0 < d) (hk : 0 ≤ k) :
    let loss := fun y : ℝ => Real.sqrt d * Real.sqrt y + k * Real.sqrt (1-y)
    (∀ y ∈ Set.Icc (0 : ℝ) 1, loss y ≤ Real.sqrt (d+k^2)) ∧
      ∃ y ∈ Set.Icc (0 : ℝ) 1, y = d/(d+k^2) ∧ loss y = Real.sqrt (d+k^2) := by
  intro loss
  have pos : 0 < d+k^2 := by positivity
  constructor
  · intro y hy
    have sy := Real.sq_sqrt hy.1
    have sc := Real.sq_sqrt (sub_nonneg.mpr hy.2)
    have sd := Real.sq_sqrt hd.le
    have bound : (loss y)^2 ≤ d+k^2 := by
      calc
        _ ≤ (Real.sqrt d^2+k^2)*(Real.sqrt y^2+Real.sqrt (1-y)^2) := by
          dsimp [loss]
          nlinarith only [sq_nonneg (Real.sqrt d*Real.sqrt (1-y)-k*Real.sqrt y)]
        _ = _ := by rw [sd,sy,sc]; ring
    exact Real.le_sqrt_of_sq_le bound
  · refine ⟨d/(d+k^2),⟨div_nonneg hd.le pos.le,(div_le_one pos).2 (by nlinarith)⟩,rfl,?_⟩
    have rest : 1-d/(d+k^2) = k^2/(d+k^2) := by field_simp
    dsimp [loss]
    rw [rest,Real.sqrt_div hd.le,Real.sqrt_div (sq_nonneg k),Real.sqrt_sq hk]
    field_simp [(Real.sqrt_pos.mpr pos).ne']
    nlinarith [Real.sq_sqrt hd.le,Real.sq_sqrt pos.le]

/-- Minimum treatment-side strength for the adverse lower confidence limit
to reach zero when the outcome-side partial R-squared is unrestricted. -/
theorem confidenceTreatmentThreshold (s d k : ℝ) (hs : 0 ≤ s)
    (hd : 0 < d) (hu : d < 1) (hk : 0 ≤ k) :
    (∃ y ∈ Set.Icc (0 : ℝ) 1, s * Real.sqrt (1-d) ≤
      Real.sqrt d * Real.sqrt y + k * Real.sqrt (1-y)) ↔
      (s^2-k^2)/(1+s^2) ≤ d := by
  obtain ⟨upper,y,hy,_,attain⟩ := confidenceWorstOutcomeStrength d k hd hk
  have red : (∃ z ∈ Set.Icc (0 : ℝ) 1, s * Real.sqrt (1-d) ≤
      Real.sqrt d * Real.sqrt z + k * Real.sqrt (1-z)) ↔
      s * Real.sqrt (1-d) ≤ Real.sqrt (d+k^2) :=
    ⟨fun ⟨z,hz,h⟩ => h.trans (upper z hz),fun h => ⟨y,hy,h.trans_eq attain.symm⟩⟩
  rw [red,div_le_iff₀ (by positivity : 0 < 1+s^2)]
  have sqL := Real.sq_sqrt (sub_nonneg.mpr hu.le)
  have sqR := Real.sq_sqrt (by positivity : 0 ≤ d+k^2)
  have posL := mul_nonneg hs (Real.sqrt_nonneg (1-d))
  have posR := Real.sqrt_nonneg (d+k^2)
  rw [← sq_le_sq₀ posL posR,mul_pow,sqL,sqR]
  constructor <;> intro h <;> nlinarith

/-- Coordinates in an orthonormal residual basis: treatment, outcome after
treatment, and a direction orthogonal to both. The resulting unit vector
has exactly the specified two squared partial correlations. -/
theorem confounderCoordinates (d y : ℝ) (hd : d ∈ Set.Ico (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    let a := Real.sqrt d
    let b := Real.sqrt (1-d) * Real.sqrt y
    let c := Real.sqrt (1-d) * Real.sqrt (1-y)
    a^2+b^2+c^2 = 1 ∧ a^2 = d ∧ b^2/(b^2+c^2) = y := by
  intro a b c
  have ha : a^2 = d := Real.sq_sqrt hd.1
  have hb : b^2 = (1-d)*y := by simp [b,mul_pow,Real.sq_sqrt,hd.2.le,hy.1]
  have hc : c^2 = (1-d)*(1-y) := by simp [c,mul_pow,Real.sq_sqrt,hd.2.le,hy.2]
  rw [ha,hb,hc]
  refine ⟨by ring,rfl,?_⟩
  rw [show (1-d)*y+(1-d)*(1-y)=1-d by ring]
  field_simp [(sub_pos.mpr hd.2).ne']

/-- Chapter 5, Manski bounds. With p the treated share, b is the observed
treated contribution minus the observed control contribution. The two free
means u and v belong to the missing potential-outcome arms. -/
theorem manskiSharp (p K b t : ℝ) (hp : 0 ≤ p) (hc : p ≤ 1) :
    (∃ u ∈ Set.Icc (0:ℝ) K, ∃ v ∈ Set.Icc (0:ℝ) K,
      t = b + (1-p)*u - p*v) ↔ t ∈ Set.Icc (b-p*K) (b+(1-p)*K) := by
  constructor
  · rintro ⟨u, ⟨hu, huK⟩, v, ⟨hv, hvK⟩, rfl⟩
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc) hu, mul_nonneg hp (sub_nonneg.mpr hvK)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr huK), mul_nonneg hp hv]
  · rintro ⟨hl, hh⟩
    let u := t - (b-p*K)
    have bounds : u ∈ Set.Icc (0:ℝ) K := by
      dsimp [u]
      constructor <;> linarith
    refine ⟨u, bounds, K-u, ⟨sub_nonneg.mpr bounds.2, sub_le_self _ bounds.1⟩, ?_⟩
    dsimp [u]
    ring

/-- Sharp ATE bounds when the two missing potential means have different
credible ranges, including negative outcomes and zero-width ranges. -/
theorem manskiArmRanges (p b L₁ U₁ L₀ U₀ t : ℝ) (hp : 0 ≤ p) (hc : p ≤ 1)
    (h₁ : L₁ ≤ U₁) (h₀ : L₀ ≤ U₀) :
    (∃ u ∈ Set.Icc L₁ U₁, ∃ v ∈ Set.Icc L₀ U₀, t = b+(1-p)*u-p*v) ↔
    t ∈ Set.Icc (b+(1-p)*L₁-p*U₀) (b+(1-p)*U₁-p*L₀) := by
  let low := b+(1-p)*L₁-p*U₀
  let high := b+(1-p)*U₁-p*L₀
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    constructor
    · linarith [mul_le_mul_of_nonneg_left hu.1 (sub_nonneg.mpr hc),mul_le_mul_of_nonneg_left hv.2 hp]
    · linarith [mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr hc),mul_le_mul_of_nonneg_left hv.1 hp]
  · rintro ⟨hl,hh⟩
    change low ≤ t at hl
    change t ≤ high at hh
    by_cases flat : high = low
    · exact ⟨L₁,⟨le_rfl,h₁⟩,U₀,⟨h₀,le_rfl⟩,le_antisymm (hh.trans_eq flat) hl⟩
    · have pos := sub_pos.mpr (lt_of_le_of_ne (hl.trans hh) (Ne.symm flat))
      let k := (t-low)/(high-low)
      have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hl) pos.le
      have hk' : k ≤ 1 := (div_le_one pos).mpr (sub_le_sub_right hh _)
      have mix : k*(high-low) = t-low := div_mul_cancel₀ _ pos.ne'
      refine ⟨L₁+k*(U₁-L₁),⟨by nlinarith [mul_nonneg hk (sub_nonneg.mpr h₁)],
        by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr h₁)]⟩,
        U₀-k*(U₀-L₀),⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr h₀)],
        by nlinarith [mul_nonneg hk (sub_nonneg.mpr h₀)]⟩,?_⟩
      dsimp only [high,low] at mix
      linarith only [mix]

/-- The interval width does not depend on either observed outcome mean. -/
theorem manskiWidth (p K b : ℝ) : (b+(1-p)*K) - (b-p*K) = K := by ring

/-- Comparing two true odds that each lie within a factor L of the nominal
odds yields the pairwise factor L squared. -/
theorem pairwiseOdds (L nominal high low : ℝ) (hL : 0 < L) (hlo : 0 < low)
    (upper : high ≤ L*nominal) (lower : nominal/L ≤ low) :
    high/low ≤ L^2 := by
  apply (div_le_iff₀ hlo).2
  have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).1 lower) hL.le
  nlinarith

/-- Inverting the equal-strength risk-ratio bias factor on [1,∞).
The E-value is the least common strength that attains the observed ratio. -/
theorem eValueThreshold (r s : ℝ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    r ≤ s^2/(2*s-1) ↔ r + Real.sqrt (r*(r-1)) ≤ s := by
  have den : 0 < 2*s-1 := by linarith
  rw [le_div_iff₀ den]
  have sq := Real.sq_sqrt (mul_nonneg (by linarith : 0 ≤ r) (by linarith : 0 ≤ r-1))
  have pos := Real.sqrt_nonneg (r*(r-1))
  constructor
  · intro h
    have hsr : r ≤ s := by
      by_contra! hlt
      have bad := mul_lt_mul_of_pos_right hlt den
      nlinarith [mul_nonneg (by linarith : 0 ≤ s) (by linarith : 0 ≤ s-1)]
    by_contra! hsmall
    have contra := mul_self_lt_mul_self (by linarith : 0 ≤ s-r)
      (by linarith : s-r < Real.sqrt (r*(r-1)))
    nlinarith
  · intro h
    have ge := mul_self_le_mul_self pos (by linarith : Real.sqrt (r*(r-1)) ≤ s-r)
    nlinarith

/-- For positive inverse odds, bounding the treatment-odds ratio is
equivalent to the two-sided interval on the inverse propensity weight. -/
theorem oddsWeightInterval (nominal actual L : ℝ)
     (ha : 0 < actual) (hL : 0 < L) :
    (1/L ≤ nominal/actual ∧ nominal/actual ≤ L) ↔
      (1+nominal/L ≤ 1+actual ∧ 1+actual ≤ 1+L*nominal) := by
  rw [div_le_div_iff₀ hL ha, div_le_iff₀ ha, add_le_add_iff_left,
    add_le_add_iff_left, div_le_iff₀ hL]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> nlinarith

/-- The inverse odds representation used in oddsWeightInterval. -/
theorem inversePropensity (p : ℝ) (hp : 0 < p) : 1/p = 1+(1-p)/p := by
  field_simp

open MeasureTheory
open scoped ENNReal

/-- Within one covariate stratum, average the two cross-multiplied
Rosenbaum inequalities over the latent population. The nominal odds
are formed after averaging treatment probabilities. -/
theorem marginalFromPairwise {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] (p : U → ℝ) (hi : Integrable p μ)
    (q G : ℝ) (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (range : ∀ᵐ u ∂μ, p u ∈ Set.Ioo (0:ℝ) 1)
    (upper : ∀ᵐ u ∂μ, q/(1-q) ≤ G*(p u/(1-p u)))
    (lower : ∀ᵐ u ∂μ, p u/(1-p u) ≤ G*(q/(1-q))) :
    let m := ∫ u, p u ∂μ
    q/(1-q) ≤ G*(m/(1-m)) ∧ m/(1-m) ≤ G*(q/(1-q)) := by
  have iq : Integrable (fun u => 1-p u) μ := (integrable_const 1).sub hi
  have avg : (∫ u, 1-p u ∂μ) = 1 - ∫ u, p u ∂μ := by
    rw [integral_sub (integrable_const 1) hi]; simp
  have positive : 0 < ∫ u, 1-p u ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae _ iq).2
    · have full : ∀ᵐ u ∂μ, u ∈ Function.support (fun u => 1-p u) :=
        range.mono fun u hu => (sub_pos.mpr hu.2).ne'
      have h := (mem_ae_iff_prob_eq_one₀ (iq.aestronglyMeasurable.nullMeasurableSet_support)).mp full
      rw [h]; norm_num
    · exact range.mono fun u hu => (sub_pos.mpr hu.2).le
  rw [avg] at positive
  have qpos := sub_pos.mpr hq.2
  have up := integral_mono_ae (iq.const_mul q) (hi.const_mul (G*(1-q))) (by
    filter_upwards [range, upper] with u hu h
    rw [← mul_div_assoc, div_le_div_iff₀ qpos (sub_pos.mpr hu.2)] at h
    change q*(1-p u) ≤ G*(1-q)*p u
    linarith only [h])
  have lo := integral_mono_ae (hi.const_mul (1-q)) (iq.const_mul (G*q)) (by
    filter_upwards [range, lower] with u hu h
    rw [← mul_div_assoc, div_le_div_iff₀ (sub_pos.mpr hu.2) qpos] at h
    change (1-q)*p u ≤ G*q*(1-p u)
    linarith only [h])
  simp only [integral_const_mul, avg] at up lo
  dsimp only
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ qpos positive,
    div_le_div_iff₀ positive qpos]
  constructor <;> linarith only [up, lo]

/-- Within one covariate stratum, every feasible weight vector has the
same total. A threshold allocation puts the largest weights above the
cutoff and the smallest below. Ties may use any feasible weight. -/
theorem thresholdMaximizes {I : Type*} [Fintype I] (mass y w best : I → ℝ)
    (c : ℝ) (nonneg : ∀ i, 0 ≤ mass i)
    (above : ∀ i, c < y i → w i ≤ best i)
    (below : ∀ i, y i < c → best i ≤ w i)
    (balance : ∑ i, mass i * best i = ∑ i, mass i * w i) :
    ∑ i, mass i*w i*y i ≤ ∑ i, mass i*best i*y i := by
  have term (i : I) : mass i*w i*y i + mass i*best i*c ≤
      mass i*best i*y i + mass i*w i*c := by
    have sign : 0 ≤ (best i - w i)*(y i-c) := by
      rcases lt_trichotomy (y i) c with h | h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (below i h)) (sub_nonpos.mpr h.le)
      · simp [h]
      · exact mul_nonneg (sub_nonneg.mpr (above i h)) (sub_nonneg.mpr h.le)
    nlinarith [mul_nonneg (nonneg i) sign]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
  simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, balance, add_le_add_iff_right] using total

/-- Under monotone selection the treated selected population comprises
always-selected units and units selected only under treatment. Stratify
their masses by the treated outcome, allowing empty cells. -/
theorem leeSelectionWeights {I : Type*} [Fintype I]
    (always extra y : I → ℝ) (ha : ∀ i, 0 ≤ always i) (he : ∀ i, 0 ≤ extra i)
    (positive : 0 < ∑ i, always i) :
    let selected := fun i => always i + extra i
    let total := ∑ i, selected i
    let mass := fun i => selected i / total
    let keep := fun i => always i / selected i
    let q := (∑ i, always i) / total
    q ∈ Set.Ioc 0 1 ∧ (∀ i, keep i ∈ Set.Icc 0 1) ∧
      (∑ i, mass i * keep i) = q ∧
      (∑ i, mass i * keep i * y i) / q = (∑ i, always i * y i) / (∑ i, always i) := by
  intro selected total mass keep q
  have dom (i) : always i ≤ selected i := le_add_of_nonneg_right (he i)
  have leTotal : (∑ i, always i) ≤ total := Finset.sum_le_sum fun i _ => dom i
  have ht := positive.trans_le leTotal
  have cell (i) : mass i * keep i = always i / total := by
    by_cases h : selected i = 0
    · have zero := le_antisymm ((dom i).trans_eq h) (ha i)
      simp [mass,keep,h,zero]
    · dsimp [mass,keep]
      field_simp [h,ht.ne'] <;> ring
  refine ⟨⟨div_pos positive ht,(div_le_one ht).mpr leTotal⟩,?_,?_,?_⟩
  · intro i
    by_cases h : selected i = 0
    · simp [keep,h]
    · have hs := lt_of_le_of_ne ((ha i).trans (dom i)) (Ne.symm h)
      exact ⟨div_nonneg (ha i) hs.le,(div_le_one hs).mpr (dom i)⟩
  · simp_rw [cell, ← Finset.sum_div]; rfl
  · simp_rw [cell,div_mul_eq_mul_div, ← Finset.sum_div]
    dsimp [q]
    field_simp [positive.ne',ht.ne']

/-- Lee trimming with finite outcome support. Lower and upper allocations
keep the required mass, allowing fractional retention at either cutoff.
The interval is sharp over all allocations with this mass. -/
theorem leeTrimmedRange {I : Type*} [Fintype I] (mass y lower upper : I → ℝ)
    (q cLow cHigh control : ℝ) (hq : 0 < q) (nonneg : ∀ i, 0 ≤ mass i)
    (validL : ∀ i, lower i ∈ Set.Icc 0 1) (validU : ∀ i, upper i ∈ Set.Icc 0 1)
    (massL : ∑ i, mass i * lower i = q) (massU : ∑ i, mass i * upper i = q)
    (low : ∀ i, (y i < cLow → lower i = 1) ∧ (cLow < y i → lower i = 0))
    (high : ∀ i, (y i < cHigh → upper i = 0) ∧ (cHigh < y i → upper i = 1)) :
    let effect := fun w : I → ℝ => (∑ i, mass i * w i * y i)/q - control
    ∀ t, (∃ w, (∀ i, w i ∈ Set.Icc 0 1) ∧ (∑ i, mass i * w i) = q ∧ effect w = t) ↔
      t ∈ Set.Icc (effect lower) (effect upper) := by
  intro effect t
  constructor
  · rintro ⟨w,valid,hw,rfl⟩
    have left := thresholdMaximizes mass y lower w cLow nonneg
      (fun i h => (low i).2 h ▸ (valid i).1) (fun i h => (low i).1 h ▸ (valid i).2) (hw.trans massL.symm)
    have right := thresholdMaximizes mass y w upper cHigh nonneg
      (fun i h => (high i).2 h ▸ (valid i).2) (fun i h => (high i).1 h ▸ (valid i).1) (massU.trans hw.symm)
    exact ⟨sub_le_sub_right (div_le_div_of_nonneg_right left hq.le) _,
      sub_le_sub_right (div_le_div_of_nonneg_right right hq.le) _⟩
  · rintro ⟨hl,hu⟩
    by_cases same : effect lower = effect upper
    · exact ⟨lower,validL,massL,le_antisymm hl (same ▸ hu)⟩
    have gap : 0 < effect upper - effect lower := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) same)
    let a := (t-effect lower)/(effect upper-effect lower)
    have ha : a ∈ Set.Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hl) gap.le,
      (div_le_one gap).mpr (sub_le_sub_right hu _)⟩
    let w := fun i => (1-a)*lower i + a*upper i
    refine ⟨w,fun i => ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) (validL i).1)
      (mul_nonneg ha.1 (validU i).1),?_⟩,?_,?_⟩
    · dsimp [w]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (validL i).2),
        mul_nonneg ha.1 (sub_nonneg.mpr (validU i).2)]
    · simp_rw [show ∀ i, mass i*w i = (1-a)*(mass i*lower i)+a*(mass i*upper i) by intro; dsimp [w]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum,massL,massU]
      ring
    · have mix : effect w = (1-a)*effect lower + a*effect upper := by
        dsimp [effect,w]
        simp_rw [show ∀ i, mass i*((1-a)*lower i+a*upper i)*y i =
          (1-a)*(mass i*lower i*y i)+a*(mass i*upper i*y i) by intro; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [mix]
      dsimp [a]
      field_simp [gap.ne']
      <;> ring

/-- Exact signed-rank tail recursion for one additional independent sign.
With probability p its rank r is added to the old sum. The weak inequality
includes all ties at the observed statistic. -/
theorem signedRankTailStep {I : Type*} [Fintype I] (mass score : I → ℝ)
    (p r t : ℝ) :
    (∑ i, ∑ b : Bool, (mass i * (if b then p else 1-p)) *
      (if t ≤ score i + (if b then r else 0) then 1 else 0)) =
      (1-p)*(∑ i, mass i*(if t ≤ score i then 1 else 0)) +
      p*(∑ i, mass i*(if t-r ≤ score i then 1 else 0)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, add_zero,
    sub_le_iff_le_add]
  ring

/-- At a conditional quantile, the mass strictly above the cutoff is at
most the target upper-tail mass, and including ties attains at least that
mass. Interpolating on ties therefore exactly balances the inverse weight. -/
theorem quantileBalances (L odds above tied : ℝ) (hL : 1 ≤ L)
    (ht : 0 ≤ tied) (small : above ≤ 1/(1+L)) (large : 1/(1+L) ≤ above+tied) :
    ∃ frac ∈ Set.Icc (0:ℝ) 1,
      above + frac*tied = 1/(1+L) ∧
      (1-above-tied)*(1+odds/L) + above*(1+L*odds) +
        tied*((1-frac)*(1+odds/L)+frac*(1+L*odds)) = 1+odds := by
  have mix : ∃ frac ∈ Set.Icc (0:ℝ) 1, above + frac*tied = 1/(1+L) := by
    by_cases h : tied = 0
    · subst tied
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
    · have pos := lt_of_le_of_ne ht (Ne.symm h)
      refine ⟨(1/(1+L)-above)/tied, ⟨div_nonneg (sub_nonneg.mpr small) ht,
        (div_le_one pos).2 (by linarith)⟩, ?_⟩
      rw [div_mul_cancel₀ _ h]
      ring
  obtain ⟨f,hf,h⟩ := mix
  refine ⟨f,hf,h,?_⟩
  calc
    _ = (1+odds/L) + (above+f*tied)*(L*odds-odds/L) := by ring
    _ = _ := by rw [h]; field_simp [show L ≠ 0 by linarith, show 1+L ≠ 0 by linarith]; ring

/-- Numerator in qb_upper. Balance on the fitted quantile allows its
weighted total to use nominal weights. Only residuals use extremal weights,
so ties have zero contribution whatever admissible weight they receive. -/
theorem quantileResidualBound {I : Type*} [Fintype I]
    (y q lo hi nominal w : I → ℝ)
    (box : ∀ i, w i ∈ Set.Icc (lo i) (hi i))
    (balance : ∑ i, w i*q i = ∑ i, nominal i*q i) :
    ∑ i, w i*y i ≤
      (∑ i, (if q i < y i then hi i else lo i)*(y i-q i)) + ∑ i, nominal i*q i := by
  have h (i : I) : w i*(y i-q i) ≤ (if q i < y i then hi i else lo i)*(y i-q i) := by
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (box i).2 (sub_nonneg.mpr h.le)
    · exact mul_le_mul_of_nonpos_right (box i).1 (sub_nonpos.mpr (le_of_not_gt h))
  calc
    _ = (∑ i, w i*(y i-q i)) + ∑ i, w i*q i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (by intro i _; ring)
    _ ≤ _ := by rw [balance]; exact add_le_add_right (Finset.sum_le_sum (fun i _ => h i)) _

/-- For the unrestricted weight box, thresholding at any feasible
weighted mean produces a feasible sorted-scan candidate at least as
large. Thus scanning the prefixes includes a global maximizer. -/
theorem boxMeanScan {I : Type*} [Fintype I] [Nonempty I] (y lo hi w : I → ℝ)
    (pos : ∀ i, 0 < lo i) (box : ∀ i, w i ∈ Set.Icc (lo i) (hi i)) :
    let mean := (∑ i, w i*y i) / ∑ i, w i
    let candidate := fun i => if mean < y i then hi i else lo i
    (∀ i, candidate i ∈ Set.Icc (lo i) (hi i)) ∧
      mean ≤ (∑ i, candidate i*y i) / ∑ i, candidate i := by
  intro m v
  have valid (i : I) : v i ∈ Set.Icc (lo i) (hi i) := by
    dsimp [v]; split_ifs
    · exact ⟨(box i).1.trans (box i).2, le_rfl⟩
    · exact ⟨le_rfl, (box i).1.trans (box i).2⟩
  have weightPos : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ => (pos i).trans_le (box i).1) Finset.univ_nonempty
  have candidatePos : 0 < ∑ i, v i :=
    Finset.sum_pos (fun i _ => (pos i).trans_le (valid i).1) Finset.univ_nonempty
  have centered : (∑ i, w i*(y i-m)) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ m]
    dsimp [m]; rw [div_mul_cancel₀ _ weightPos.ne', sub_self]
  have improvement (i : I) : w i*(y i-m) ≤ v i*(y i-m) := by
    dsimp [v]; split_ifs with h
    · exact mul_le_mul_of_nonneg_right (box i).2 (sub_nonneg.mpr h.le)
    · exact mul_le_mul_of_nonpos_right (box i).1 (sub_nonpos.mpr (le_of_not_gt h))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => improvement i)
  rw [centered] at h
  simp_rw [mul_sub] at h
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h
  exact ⟨valid, (le_div_iff₀ candidatePos).2 (by linarith only [h])⟩

/-- Conditional on one treatment per pair, a and b are the two positive
assignment masses. Their odds ratio determines the signed-rank bounds. -/
theorem matchedSignBounds (a b G : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < G) :
    (1/G ≤ a/b ∧ a/b ≤ G) ↔
    (1/(1+G) ≤ a/(a+b) ∧ a/(a+b) ≤ G/(1+G)) := by
  have den : 0 < 1+G := by linarith
  rw [div_le_div_iff₀ hg hb, div_le_iff₀ hb, div_le_div_iff₀ den (add_pos ha hb),
    div_le_div_iff₀ (add_pos ha hb) den]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- Conditional sign probability when hidden assignment odds multiply
a positive baseline pair odds ratio rather than starting at even odds. -/
theorem matchedBaselineOdds (a b o G : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ho : 0 < o) (hg : 0 < G) :
    (o/G ≤ a/b ∧ a/b ≤ G*o) ↔
    (o/(G+o) ≤ a/(a+b) ∧ a/(a+b) ≤ G*o/(1+G*o)) := by
  have den : 0 < 1+G*o := by positivity
  rw [div_le_div_iff₀ hg hb, div_le_iff₀ hb,
    div_le_div_iff₀ (add_pos hg ho) (add_pos ha hb),
    div_le_div_iff₀ (add_pos ha hb) den]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> nlinarith only [h,k]

/-- Couple sign assignments by using the same uniform draw for each
pair at both probabilities. Every upper-tail event is increasing in
every sign probability when the ranks are nonnegative. -/
theorem signedRankUpperTail {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) (draw : Ω → I → ℝ) (rank p upper : I → ℝ)
    (hr : ∀ i, 0 ≤ rank i) (hp : ∀ i, p i ≤ upper i) (t : ℝ) :
    μ {ω | t ≤ ∑ i, if draw ω i ≤ p i then rank i else 0} ≤
    μ {ω | t ≤ ∑ i, if draw ω i ≤ upper i then rank i else 0} := by
  apply measure_mono
  intro ω h
  simp only [Set.mem_setOf_eq] at h ⊢
  apply le_trans h
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : draw ω i ≤ p i
  · simp [hi, hi.trans (hp i)]
  · simp only [if_neg hi]
    split_ifs <;> simp [hr]

/-- For a move to the right, each observation at or below q contributes
the full increase in the hinge term of quantile loss; the rest contribute
a nonnegative increase. Summing gives a lower bound on excess risk. -/
theorem quantileRiskRight {I : Type*} [Fintype I] (w y : I → ℝ)
    (q t τ : ℝ) (right : q ≤ t) (positive : ∀ i, 0 ≤ w i) :
    (∑ i, w i * ((if y i ≤ q then 1 else 0) - τ)) * (t-q) ≤
      ∑ i, w i * ((max 0 (t-y i) + τ*(y i-t)) -
        (max 0 (q-y i) + τ*(y i-q))) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (positive i)
  by_cases hi : y i ≤ q
  · simp only [if_pos hi, max_eq_right (sub_nonneg.mpr hi),
      max_eq_right (sub_nonneg.mpr (hi.trans right))]
    nlinarith only []
  · simp only [if_neg hi, max_eq_left (sub_nonpos.mpr (le_of_not_ge hi))]
    nlinarith only [le_max_left 0 (t-y i)]

/-- On the left of q, an observation tied at q lies above the candidate
threshold. The lower slope bound uses the mass strictly below q. -/
theorem quantileRiskLeft {I : Type*} [Fintype I] (w y : I → ℝ)
    (q t τ : ℝ) (left : t ≤ q) (positive : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (τ - (if y i < q then 1 else 0))) * (q-t) ≤
      ∑ i, w i * ((max 0 (t-y i) + τ*(y i-t)) -
        (max 0 (q-y i) + τ*(y i-q))) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (positive i)
  by_cases hi : y i < q
  · simp only [if_pos hi, max_eq_right (sub_nonneg.mpr hi.le)]
    nlinarith only [le_max_right 0 (t-y i)]
  · have h := le_of_not_gt hi
    simp only [if_neg hi, max_eq_left (sub_nonpos.mpr h),
      max_eq_left (sub_nonpos.mpr (left.trans h))]
    ring_nf
    exact le_rfl

/-- When the quantile level is strictly inside a jump in the weighted
distribution, quantile risk separates linearly in both directions. -/
theorem quantileRiskMargin {I : Type*} [Fintype I] (w y : I → ℝ) (q t τ γ : ℝ)
    (positive : ∀ i, 0 ≤ w i)
    (below : γ ≤ ∑ i, w i * (τ - (if y i < q then 1 else 0)))
    (above : γ ≤ ∑ i, w i * ((if y i ≤ q then 1 else 0) - τ)) :
    γ * |t-q| ≤ ∑ i, w i * ((max 0 (t-y i) + τ*(y i-t)) -
        (max 0 (q-y i) + τ*(y i-q))) := by
  rcases le_total q t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (mul_le_mul_of_nonneg_right above (sub_nonneg.mpr h)).trans
      (quantileRiskRight w y q t τ h positive)
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact (mul_le_mul_of_nonneg_right below (sub_nonneg.mpr h)).trans
      (quantileRiskLeft w y q t τ h positive)

/-- Each observation's sharp upper-bound numerator is its nominal
weighted outcome plus a constant multiple of its weighted quantile loss.
Thus ties among optimal regression coefficients preserve the bound value. -/
theorem quantileBoundLossIdentity (y q e L : ℝ) (he : 0 < e) (hL : 1 ≤ L) :
    (y-q)*(1+(if q ≤ y then L else 1/L)*((1-e)/e)) + q/e =
      y/e + (L-1/L)*((1-e)/e)*
        (max 0 (q-y) + (L/(1+L))*(y-q)) := by
  have pos : 0 < L := by linarith
  have den : 0 < 1+L := by linarith
  by_cases h : q ≤ y
  · rw [if_pos h, max_eq_left (sub_nonpos.mpr h)]
    field_simp [he.ne', pos.ne', den.ne']
    ring
  · rw [if_neg h, max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    field_simp [he.ne', pos.ne', den.ne']
    ring

/-- Consistency of the sharp endpoint as an optimal value. Neither a
unique optimal coefficient nor convergence of the fitted coefficients
is needed. All three sums entering the endpoint use the same scaling. -/
theorem quantileEndpointLimit {B : Type*} (risk : B → ℝ) (emp : ℕ → B → ℝ)
    (fit : ℕ → B) (optimum : B) (err opt base weight : ℕ → ℝ) (b w L : ℝ)
    (minimal : ∀ c, risk optimum ≤ risk c)
    (uniformRisk : ∀ n c, |emp n c - risk c| ≤ err n)
    (nearMin : ∀ n, emp n (fit n) ≤ emp n optimum + opt n)
    (optNonneg : ∀ n, 0 ≤ opt n)
    (small : Filter.Tendsto (fun n => err n + opt n) Filter.atTop (nhds 0))
    (baseLimit : Filter.Tendsto base Filter.atTop (nhds b))
    (weightLimit : Filter.Tendsto weight Filter.atTop (nhds w)) (hw : 0 < w) :
    Filter.Tendsto (fun n => (base n + (L-1/L)*emp n (fit n))/weight n)
      Filter.atTop (nhds ((b+(L-1/L)*risk optimum)/w)) := by
  have value : Filter.Tendsto (fun n => emp n (fit n)) Filter.atTop (nhds (risk optimum)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (small.eventually_lt_const hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have low := (abs_le.mp (uniformRisk n (fit n))).1
    have high := (abs_le.mp (uniformRisk n optimum)).2
    constructor <;> linarith [minimal (fit n), nearMin n, optNonneg n, hN n hn]
  exact (baseLimit.add (tendsto_const_nhds.mul value)).div weightLimit hw.ne'

/-- Weighted quantile regression in the sharp bound. A separated
population risk and uniformly convergent sample risks imply consistency
of approximate minimizers, allowing a vanishing optimization error. -/
theorem quantileFitConsistency {B : Type*} [PseudoMetricSpace B]
    (risk : B → ℝ) (emp : ℕ → B → ℝ) (fit : ℕ → B) (truth : B)
    (err opt : ℕ → ℝ)
    (uniformRisk : ∀ n b, |emp n b - risk b| ≤ err n)
    (nearMin : ∀ n, emp n (fit n) ≤ emp n truth + opt n)
    (small : Filter.Tendsto (fun n => 2*err n + opt n) Filter.atTop (nhds 0))
    (separated : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ b, ε ≤ dist b truth → risk truth + δ ≤ risk b) :
    Filter.Tendsto fit Filter.atTop (nhds truth) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ, hδ, gap⟩ := separated ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (small.eventually_lt_const hδ)
  refine ⟨N, fun n hn => ?_⟩
  by_contra! far
  have lower := (abs_le.mp (uniformRisk n (fit n))).1
  have upper := (abs_le.mp (uniformRisk n truth)).2
  have total := hN n hn
  linarith [gap (fit n) far, nearMin n]

/-- In qb_upper the inverse-odds weight is Lipschitz on arm
probabilities bounded below by c, with constant 1/c². -/
theorem inverseOddsError (p q c : ℝ) (hc : 0 < c) (hp : c ≤ p) (hq : c ≤ q) :
    |(1-p)/p - (1-q)/q| ≤ |p-q| / c^2 := by
  have pp := hc.trans_le hp
  have pq := hc.trans_le hq
  have eqn : (1-p)/p - (1-q)/q = (q-p)/(p*q) := by
    field_simp
    ring
  rw [eqn, abs_div, abs_sub_comm q p, abs_of_pos (mul_pos pp pq)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc)
  simpa [sq] using mul_le_mul hp hq hc.le pp.le

/-- For any candidate quantile predictor, bounding its observation losses
by the same envelope turns a uniform propensity error into an objective
error. Use normalized losses to obtain an average-risk bound. -/
theorem estimatedOddsRiskGap {I : Type*} [Fintype I]
    (p q loss envelope : I → ℝ) (c δ : ℝ) (hc : 0 < c)
    (hp : ∀ i, c ≤ p i) (hq : ∀ i, c ≤ q i) (err : ∀ i, |p i-q i| ≤ δ)
    (bounded : ∀ i, |loss i| ≤ envelope i) :
    |(∑ i, ((1-p i)/p i)*loss i) - (∑ i, ((1-q i)/q i)*loss i)| ≤
      (δ/c^2) * ∑ i, envelope i := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← sub_mul, abs_mul]
  exact mul_le_mul ((inverseOddsError _ _ _ hc (hp i) (hq i)).trans
    (div_le_div_of_nonneg_right (err i) (sq_nonneg c))) (bounded i) (abs_nonneg _)
    (div_nonneg ((abs_nonneg _).trans (err i)) (sq_nonneg c))

/-- Lower percentile endpoint = estimate plus a lower quantile of
centered bootstrap draws. Its failure is controlled by the upper tail of
the sampling error and the probability of insufficient bootstrap offset. -/
theorem percentileLowerMiss {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fit offset : Ω → ℝ)
    (truth c : ℝ) :
    μ.real {ω | truth < fit ω + offset ω} ≤
      μ.real {ω | c < fit ω - truth} + μ.real {ω | -c < offset ω} := by
  apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω h
  change c < fit ω - truth ∨ -c < offset ω
  change truth < fit ω + offset ω at h
  by_cases large : c < fit ω - truth
  · exact Or.inl large
  · exact Or.inr (by linarith)

/-- The upper percentile endpoint needs the opposite sampling tail. -/
theorem percentileUpperMiss {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fit offset : Ω → ℝ)
    (truth c : ℝ) :
    μ.real {ω | fit ω + offset ω < truth} ≤
      μ.real {ω | fit ω - truth < -c} + μ.real {ω | offset ω < c} := by
  apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω h
  change fit ω - truth < -c ∨ offset ω < c
  change fit ω + offset ω < truth at h
  by_cases large : fit ω - truth < -c
  · exact Or.inl large
  · exact Or.inr (by linarith)

/-- A percentile upper endpoint for an empirical bootstrap mean cannot
exceed every resampled mean. With 100 independent binary observations and
event rate 1%, an all-zero sample forces that endpoint below the target. -/
theorem rareOutcomeBootstrapMiss (μ : Measure Bool) [IsProbabilityMeasure μ]
    (zeroMass : μ {false} = 99/100)
    (upper : (Fin 100 → Bool) → ℝ)
    (inRange : ∀ x, ∃ draw : Fin 100 → Fin 100,
      upper x ≤ (∑ i, if x (draw i) then (1 : ℝ) else 0) / 100) :
    (99/100 : ℝ≥0∞)^100 ≤ (Measure.pi (fun _ : Fin 100 => μ))
      {x | upper x < 1/100} := by
  let zeros := Set.pi (Set.univ : Set (Fin 100)) (fun _ => ({false} : Set Bool))
  have mass : (Measure.pi (fun _ : Fin 100 => μ)) zeros = (99/100 : ℝ≥0∞)^100 := by
    dsimp [zeros]
    rw [Measure.pi_pi]
    simp [zeroMass]
  rw [← mass]
  apply measure_mono
  intro x hx
  obtain ⟨draw, bound⟩ := inRange x
  have allZero : ∀ i, x i = false := fun i => hx i (Set.mem_univ i)
  simp [allZero] at bound
  change upper x < 1/100
  linarith

/-- At one prespecified sensitivity level, one-sided error control for
each endpoint gives simultaneous coverage of the entire identified set.
The two endpoint estimates may be arbitrarily dependent. -/
theorem boundIntervalCoverage {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lo hi : Ω → ℝ) (L U α β : ℝ)
    (hlo : Measurable lo) (hhi : Measurable hi)
    (lowerTail : μ.real {ω | L < lo ω} ≤ α)
    (upperTail : μ.real {ω | hi ω < U} ≤ β) :
    1 - (α + β) ≤ μ.real {ω | lo ω ≤ L ∧ U ≤ hi ω} := by
  let good := {ω | lo ω ≤ L ∧ U ≤ hi ω}
  have measurable : MeasurableSet good :=
    (measurableSet_le hlo measurable_const).inter (measurableSet_le measurable_const hhi)
  have bad : goodᶜ = {ω | L < lo ω} ∪ {ω | hi ω < U} := by
    ext ω
    change ¬ (lo ω ≤ L ∧ U ≤ hi ω) ↔ L < lo ω ∨ hi ω < U
    rw [not_and_or, not_le, not_le]
  have h := (measureReal_union_le (μ := μ) {ω | L < lo ω} {ω | hi ω < U}).trans
    (add_le_add lowerTail upperTail)
  rw [← bad, measureReal_compl measurable] at h
  have h' : 1 - μ.real good ≤ α + β := by simpa using h
  change 1 - (α + β) ≤ μ.real good
  linarith

/-- After subtracting the nominal numerator, the upper-bound objective
charges positive residuals at L-1 and negative residual magnitudes at
1-1/L. Both prices rise with L. Minimization over the same family of
linear predictors preserves the ordering, even with different optimizers. -/
theorem nestedQuantileObjectives {B I : Type*} [Fintype I]
    (w : I → ℝ) (r : B → I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (L K : ℝ) (pos : 0 < L) (ordered : L ≤ K) (bL bK : B) :
    let obj := fun (a : ℝ) (b : B) => ∑ i, w i *
      ((a-1)*max 0 (r b i) + (1-1/a)*max 0 (-r b i))
    (∀ b, obj L bL ≤ obj L b) → obj L bL ≤ obj K bK := by
  intro obj optimal
  refine (optimal bK).trans (Finset.sum_le_sum ?_)
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_right ordered 1) (le_max_left ..)
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le pos ordered) 1)
      (le_max_left ..)

/-- For a nonincreasing lower confidence endpoint, finding any positive
endpoint at or beyond a fixed first null grid point entails a one-sided
coverage error there. No independence between levels is required. -/
theorem gridPositiveTail {Ω J : Type*} [MeasurableSpace Ω] [LinearOrder J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (lo : Ω → J → ℝ)
    (k : J) (target α : ℝ) (null : target ≤ 0)
    (nested : ∀ ω, Antitone (lo ω)) (tail : μ.real {ω | target < lo ω k} ≤ α) :
    μ.real {ω | ∃ j, k ≤ j ∧ 0 < lo ω j} ≤ α := by
  refine (measureReal_mono ?_).trans tail
  rintro ω ⟨j, hj, hpos⟩
  exact null.trans_lt (hpos.trans_le (nested ω hj))

/-- After inspecting all grid points, a decisive but incorrect sign
classification at the selected point requires at least one missed
Monte Carlo interval. No independence across grid points is needed. -/
theorem selectedBootstrapSignError {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (pick : Ω → J)
    (p : J → ℝ) (lo hi : Ω → J → ℝ) (τ : ℝ) (α : J → ℝ)
    (tails : ∀ j, μ.real {ω | ¬ (lo ω j ≤ p j ∧ p j ≤ hi ω j)} ≤ α j) :
    μ.real {ω | (hi ω (pick ω) < τ ∧ τ ≤ p (pick ω)) ∨
      (τ < lo ω (pick ω) ∧ p (pick ω) ≤ τ)} ≤ ∑ j, α j := by
  let bad := fun j => {ω | ¬ (lo ω j ≤ p j ∧ p j ≤ hi ω j)}
  apply (measureReal_mono (μ := μ) (s₂ := ⋃ j, bad j) ?_).trans
    ((measureReal_iUnion_fintype_le bad).trans (Finset.sum_le_sum (fun j _ => tails j)))
  intro ω h
  apply Set.mem_iUnion.mpr
  refine ⟨pick ω, ?_⟩
  rintro ⟨lower, upper⟩
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> linarith

/-- Unequal confounder strengths. For a harmful observed risk ratio above
one, the first association must strictly exceed the ratio before any
finite second association can supply the required bias factor. -/
theorem unequalStrengthThreshold (r a b : ℝ) (hr : 1 < r)
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    r ≤ a*b/(a+b-1) ↔ r < a ∧ r*(a-1)/(a-r) ≤ b := by
  rw [le_div_iff₀ (by linarith : 0 < a+b-1)]
  constructor
  · intro h
    have strict : r < a := by
      by_contra! bad
      nlinarith [mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr hb),
        mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hr.le)]
    exact ⟨strict, (div_le_iff₀ (sub_pos.mpr strict)).mpr (by nlinarith)⟩
  · rintro ⟨strict,h⟩
    have bound := (div_le_iff₀ (sub_pos.mpr strict)).mp h
    nlinarith

/-- Within one measured stratum, bound the risk ratio due solely to a
change of confounder distribution. Risks are scaled by their positive
minimum. No binary restriction on the confounder is needed. -/
theorem confounderRiskRatioBound {I : Type*} [Fintype I]
    (p q y : I → ℝ) (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (pn : ∑ i, p i = 1) (qn : ∑ i, q i = 1)
    (ratio : ∀ i, p i ≤ a*q i) (risk : ∀ i, y i ∈ Set.Icc 1 b) :
    (∑ i, p i*y i)/(∑ i, q i*y i) ≤ a*b/(a+b-1) := by
  have low : 1 ≤ ∑ i, q i*y i := calc
    1 = ∑ i, q i*1 := by simpa using qn.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (risk i).1 (hq i)
  have high : (∑ i, p i*y i) ≤ b := calc
    _ ≤ ∑ i, p i*b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (risk i).2 (hp i)
    _ = b := by rw [← Finset.sum_mul, pn, one_mul]
  have excess := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_right (ratio i) (sub_nonneg.mpr (risk i).1)
  simp_rw [mul_sub, mul_one, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, pn, qn] at excess
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr excess) (by linarith : 0 ≤ b)]

/-- A binary confounder attains the bias bound. Everyone treated has
the high-risk profile, compared with a fraction 1/a of controls. The
event risks in the two profiles are 1 and 1/b in either group. -/
theorem confounderRiskRatioSharp (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let q := 1/a
    let low := 1/b
    q ∈ Set.Icc (0:ℝ) 1 ∧ low ∈ Set.Ioc (0:ℝ) 1 ∧
      1 ≤ a*q ∧ 0 ≤ a*(1-q) ∧
      1 / (q + (1-q)*low) = a*b/(a+b-1) := by
  dsimp
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have aq : 1/a ≤ 1 := (div_le_iff₀ ap).mpr (by linarith)
  refine ⟨⟨(one_div_pos.mpr ap).le, aq⟩,
    ⟨one_div_pos.mpr bp, (div_le_iff₀ bp).mpr (by linarith)⟩, ?_,
    mul_nonneg ap.le (sub_nonneg.mpr aq), ?_⟩
  · rw [mul_one_div_cancel ap.ne']
  · have den : 0 < 1/a + (1-1/a)*(1/b) :=
      add_pos_of_pos_of_nonneg (one_div_pos.mpr ap)
        (mul_nonneg (sub_nonneg.mpr aq) (one_div_pos.mpr bp).le)
    rw [div_eq_div_iff den.ne' (show 0 < a+b-1 by linarith).ne']
    field_simp [ap.ne', bp.ne']
    <;> ring

/-- In a measured stratum, standardize each potential-outcome risk
over the same treated/control mixture. A selection factor bound B for
each outcome surface bounds the observed RR relative to the causal RR. -/
theorem standardizedRiskRatioBound (t B t₁ c₁ t₀ c₀ : ℝ)
    (share : t ∈ Set.Icc 0 1) (pt : 0 ≤ t₁) (pc : 0 < c₀)
    (den : 0 < t*t₀ + (1-t)*c₀)
    (treatedSurface : t₁ ≤ B*c₁) (controlSurface : t₀ ≤ B*c₀) :
    t₁/c₀ ≤ B*((t*t₁ + (1-t)*c₁)/(t*t₀ + (1-t)*c₀)) := by
  rw [← mul_div_assoc, div_le_div_iff₀ pc den]
  have h₀ := mul_le_mul_of_nonneg_left controlSurface (mul_nonneg share.1 pt)
  have h₁ := mul_le_mul_of_nonneg_left treatedSurface
    (mul_nonneg (sub_nonneg.mpr share.2) pc.le)
  linarith

/-- Standardizing both arm risks to a common population weights the
profile-specific risk ratios by their contributions to baseline risk. -/
theorem standardizedRatioWeights {I : Type*} [Fintype I]
    (p base rr : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hb : ∀ i, 0 ≤ base i)
    (positive : 0 < ∑ i, p i * base i) :
    let w := fun i => p i * base i / (∑ j, p j * base j)
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, p i * (base i * rr i)) / (∑ i, p i * base i) = ∑ i, w i * rr i := by
  intro w
  refine ⟨fun i => div_nonneg (mul_nonneg (hp i) (hb i)) positive.le, ?_, ?_⟩
  · simp only [w, ← Finset.sum_div, div_self positive.ne']
  · simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, mul_assoc]

end CausalEconometrics.Sensitivity
namespace CausalEconometrics.Sensitivity
/-- A row of a left inverse of the predictor design recovers one
coefficient change from the changes in the fitted quantiles. -/
theorem quantileCoefficientMargin {X I : Type*} [Fintype X] [Fintype I]
    (mass a gap q t : X → ℝ) (w y : X → I → ℝ) (τ C delta : ℝ)
    (hm : ∀ x, 0 ≤ mass x) (hw : ∀ x i, 0 ≤ w x i)
    (below : ∀ x, gap x ≤ ∑ i, w x i * (τ - (if y x i < q x then 1 else 0)))
    (above : ∀ x, gap x ≤ ∑ i, w x i * ((if y x i ≤ q x then 1 else 0) - τ))
    (reconstruct : delta = ∑ x, a x*(t x-q x))
    (bounded : ∀ x, |a x| ≤ C*(mass x*gap x)) (hC : 0 ≤ C) :
    |delta| ≤ C * ∑ x, mass x * ∑ i, w x i *
      ((max 0 (t x-y x i) + τ*(y x i-t x)) -
       (max 0 (q x-y x i) + τ*(y x i-q x))) := by
  rw [reconstruct, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul]
  calc
    _ ≤ (C*(mass x*gap x))*|t x-q x| :=
      mul_le_mul_of_nonneg_right (bounded x) (abs_nonneg _)
    _ = C*(mass x*(gap x*|t x-q x|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (quantileRiskMargin (w x) (y x) (q x) (t x) τ (gap x)
        (hw x) (below x) (above x)) (hm x)) hC
end CausalEconometrics.Sensitivity
namespace CausalEconometrics.Sensitivity

/-- A balanced quantile-loss subgradient gives a margin on the fitted rows.
Here d is the proposed change in fitted values and s is the dual score. -/
theorem quantileDualMargin {I : Type*} [Fintype I] (w r d s : I → ℝ) (τ γ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (balance : ∑ i, s i*d i = 0)
    (pos : ∀ i, 0 < r i → s i = w i*τ)
    (neg : ∀ i, r i < 0 → s i = w i*(τ-1))
    (interior : ∀ i, r i = 0 →
      w i*(τ-1)+γ ≤ s i ∧ s i ≤ w i*τ-γ) :
    (∑ i, if r i = 0 then γ*|d i| else 0) ≤
      ∑ i, w i*((max 0 (d i-r i) + τ*(r i-d i)) -
        (max 0 (-r i) + τ*r i)) := by
  conv_rhs => rw [← add_zero (∑ i, w i * _)]; rhs; rw [← balance]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h0 := hw i
  have m := le_max_right (0:ℝ) (d i-r i)
  have z := le_max_left (0:ℝ) (d i-r i)
  rcases lt_trichotomy (r i) 0 with hr|hr|hr
  · rw [if_neg hr.ne, neg i hr, max_eq_right (neg_nonneg.mpr hr.le)]
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr m)]
  · obtain ⟨lo,hi⟩ := interior i hr
    simp only [hr, if_true, sub_zero, neg_zero, max_self, mul_zero, add_zero] at *
    rcases le_total 0 (d i) with hd|hd
    · rw [abs_of_nonneg hd, max_eq_right hd]
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) hd]
    · rw [abs_of_nonpos hd, max_eq_left hd]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (neg_nonneg.mpr hd)]
  · rw [if_neg hr.ne', pos i hr, max_eq_left (neg_nonpos.mpr hr.le)]
    nlinarith [mul_nonneg h0 z]
end CausalEconometrics.Sensitivity
namespace CausalEconometrics.Sensitivity
/-- Grouping repeated bootstrap draws by original row preserves every
candidate's objective, also when the fitted weights depend on the sample. -/
theorem bootstrapWeightedObjective {D I : Type*} [Fintype D] [Fintype I] [DecidableEq I]
    (row : D → I) (weight loss : I → ℝ) :
    ∑ d, weight (row d)*loss (row d) =
      ∑ i, ((Finset.univ.filter fun d => row d = i).card : ℝ)*weight i*loss i := by
  classical
  calc
    _ = ∑ d, ∑ i, if row d = i then weight i*loss i else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp [mul_assoc]
end CausalEconometrics.Sensitivity
namespace CausalEconometrics.Sensitivity
/-- Population check loss for a binary outcome is minimized at zero or one. -/
theorem binaryQuantileMinimum (p τ : ℝ)
    (ht : 0 ≤ τ) (ht1 : τ ≤ 1) :
    let risk := fun q : ℝ => (1-p)*(max 0 q - τ*q) +
      p*(max 0 (q-1) + τ*(1-q))
    (∀ q, min (p*τ) ((1-p)*(1-τ)) ≤ risk q) ∧
      ∃ q ∈ ({0,1} : Set ℝ), risk q = min (p*τ) ((1-p)*(1-τ)) := by
  intro risk
  constructor
  · intro q
    by_cases low : q ≤ 0
    · apply (min_le_left _ _).trans
      dsimp [risk]
      rw [max_eq_left low,max_eq_left (by linarith : q-1 ≤ 0)]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht low]
    by_cases high : 1 ≤ q
    · apply (min_le_right _ _).trans
      dsimp [risk]
      rw [max_eq_right (by linarith : 0 ≤ q),max_eq_right (by linarith : 0 ≤ q-1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr high)]
    dsimp [risk]
    rw [max_eq_right (by linarith : 0 ≤ q),max_eq_left (by linarith : q-1 ≤ 0)]
    rcases le_total (p*τ) ((1-p)*(1-τ)) with h|h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (by linarith : 0 ≤ q) (by nlinarith : 0 ≤ 1-p-τ)]
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-q) (by nlinarith : 0 ≤ p+τ-1)]
  · rcases le_total (p*τ) ((1-p)*(1-τ)) with h|h
    · exact ⟨0,by simp,by simp [risk,min_eq_left h]⟩
    · exact ⟨1,by simp,by simp [risk,min_eq_right h]⟩
end CausalEconometrics.Sensitivity
namespace CausalEconometrics.Sensitivity
/-- Exact perturbation of the binary sensitivity endpoint at the tie,
including both one-sided slopes. -/
theorem binaryEndpointAtTie (e L h : ℝ) (hL : 1 < L) :
    let p := 1/(1+L)
    let U := fun x : ℝ => x + (1-e)*min ((L-1)*x) ((1-1/L)*(1-x))
    U (p+h)-U p = if h ≤ 0 then (1+(1-e)*(L-1))*h
      else (1-(1-e)*(1-1/L))*h := by
  intro p U
  have nz : L ≠ 0 := by linarith
  have den : 1+L ≠ 0 := by linarith
  have tie : (L-1)*p = (1-1/L)*(1-p) := by
    dsimp [p]
    field_simp
    <;> ring
  have sep : 0 ≤ (L-1)+(1-1/L) := by
    have := one_div_le_one_div_of_le zero_lt_one hL.le
    simp only [one_div_one] at this
    linarith
  dsimp [U]
  rw [min_eq_left tie.le]
  by_cases hh : h ≤ 0
  · rw [if_pos hh, min_eq_left]
    · ring
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos sep hh]
  · rw [if_neg hh, min_eq_right]
    · nlinarith [congrArg (fun t : ℝ => (1-e)*t) tie]
    · nlinarith [mul_nonneg sep (le_of_not_ge hh)]
end CausalEconometrics.Sensitivity
namespace CausalEconometrics.Sensitivity
/-- At the binary tie, an unbiased success fraction incurs endpoint bias
proportional to its mean absolute error, for any finite sampling law. -/
theorem binaryTieMeanBias {I : Type*} [Fintype I] (mass err : I → ℝ)
    (e L : ℝ) (hL : 1 < L) (center : ∑ i, mass i*err i = 0) :
    let p := 1/(1+L)
    let U := fun x : ℝ => x + (1-e)*min ((L-1)*x) ((1-1/L)*(1-x))
    ∑ i, mass i*(U (p+err i)-U p) =
      -((1-e)*(L-1/L)/2) * ∑ i, mass i*|err i| := by
  intro p U
  let k := (1-e)*(L-1/L)/2
  let a := 1+(1-e)*(L-1)-k
  have each (i : I) : mass i*(U (p+err i)-U p) =
      a*(mass i*err i)-k*(mass i*|err i|) := by
    rw [show U (p+err i)-U p = _ from binaryEndpointAtTie e L (err i) hL]
    by_cases h : err i ≤ 0
    · rw [if_pos h, abs_of_nonpos h]; dsimp [a,k]; ring
    · rw [if_neg h, abs_of_nonneg (le_of_not_ge h)]; dsimp [a,k]; ring
  simp_rw [each, Finset.sum_sub_distrib, ← Finset.mul_sum, center]
  dsimp [k]
  ring
end CausalEconometrics.Sensitivity
namespace CausalEconometrics.Sensitivity
/-- Condition on a nonempty arm count. The change in the estimated share
shifts the endpoint even before the within-arm sampling error is applied. -/
theorem binaryTieConditionalBias {I : Type*} [Fintype I] (mass err : I → ℝ)
    (e share L : ℝ) (hL : 1 < L) (total : ∑ i, mass i = 1)
    (center : ∑ i, mass i*err i = 0) :
    let p := 1/(1+L)
    let penalty := fun x : ℝ => min ((L-1)*x) ((1-1/L)*(1-x))
    let U := fun a x : ℝ => x + (1-a)*penalty x
    ∑ i, mass i*(U share (p+err i)-U e p) =
      (e-share)*penalty p - ((1-share)*(L-1/L)/2)*∑ i, mass i*|err i| := by
  intro p penalty U
  have split (i : I) : mass i*(U share (p+err i)-U e p) =
      mass i*(U share (p+err i)-U share p) + mass i*((e-share)*penalty p) := by
    dsimp [U]; ring
  simp_rw [split, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]
  rw [show ∑ i, mass i*(U share (p+err i)-U share p) = _ from
    binaryTieMeanBias mass err share L hL center]
  ring
end CausalEconometrics.Sensitivity
