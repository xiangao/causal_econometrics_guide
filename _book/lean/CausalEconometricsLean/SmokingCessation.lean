import Mathlib

namespace CausalEconometrics.SmokingCessation

/-- Conditional mean of the chapter's augmented score minus the true
conditional contrast, with true propensity p and working propensity q. -/
theorem scoreBias (p q m1 m0 f1 f0 : ℝ) (hq : 0 < q) (hu : q < 1) :
    (f1 + p * (m1-f1)/q - (f0 + (1-p)*(m0-f0)/(1-q))) - (m1-m0) =
    (p-q)*((m1-f1)/q + (m0-f0)/(1-q)) := by
  field_simp [ne_of_gt hq, ne_of_gt (sub_pos.mpr hu)]
  ring

/-- When the raw propensity is correct, the entire population bias from
clipping comes from the two tails, with their original population weights. -/
theorem clippingTailBias {I : Type*} [Fintype I] (w p m1 m0 f1 f0 : I → ℝ)
    (ε : ℝ) (lo : 0 < ε) (hi : ε < 1/2) :
    let q := fun i => min (max (p i) ε) (1-ε)
    let drift := fun i t => (p i-t)*((m1 i-f1 i)/t + (m0 i-f0 i)/(1-t))
    (∑ i, w i * ((f1 i + p i*(m1 i-f1 i)/q i -
      (f0 i + (1-p i)*(m0 i-f0 i)/(1-q i))) - (m1 i-m0 i))) =
    (∑ i, if p i < ε then w i * drift i ε else 0) +
    (∑ i, if 1-ε < p i then w i * drift i (1-ε) else 0) := by
  intro q drift
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have bounds : 0 < q i ∧ q i < 1 := by
    exact ⟨lt_min (lt_of_lt_of_le lo (le_max_right ..)) (by linarith),
      lt_of_le_of_lt (min_le_right ..) (by linarith)⟩
  rw [scoreBias _ _ _ _ _ _ bounds.1 bounds.2]
  by_cases low : p i < ε
  · simp [q,drift,low,show ¬1-ε < p i by linarith,max_eq_right low.le,min_eq_left (show ε ≤ 1-ε by linarith)]
  · by_cases high : 1-ε < p i
    · simp [q,drift,low,high,max_eq_left (le_of_not_gt low),min_eq_right high.le]
    · simp [q,low,high,max_eq_left (le_of_not_gt low),min_eq_left (le_of_not_gt high)]

/-- Even an exactly fitted raw propensity can leave drift after clipping.
Here both true outcome means are zero, the fitted treated mean is one,
and the true propensity is one half of the lower clipping threshold. -/
theorem clippedPropensityDrift (ε : ℝ) (lo : 0 < ε) (hi : ε < 1/2) :
    let p := ε/2
    let q := min (max p ε) (1-ε)
    (1 + p*(0-1)/q - (0 + (1-p)*(0-0)/(1-q))) - (0-0) = 1/2 := by
  dsimp only
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]
  field_simp [lo.ne', (show 1-ε ≠ 0 by linarith)]
  <;> ring

/-- Squared sample standard error for an affine binary score. In the
clipping example the intercept is one and the slope is minus one hundred. -/
theorem binaryScoreSampleSE {n : ℕ} (hn : 1 < n) (a : Fin n → ℝ)
    (binary : ∀ i, a i = 0 ∨ a i = 1) (c b : ℝ) :
    let rate := (∑ i, a i) / n
    let mean := (∑ i, (c + b*a i)) / n
    (∑ i, (c + b*a i - mean)^2) / ((n:ℝ)*(n-1)) =
      b^2 * rate*(1-rate)/(n-1) := by
  intro rate mean
  have pos : (1:ℝ) < n := by exact_mod_cast hn
  have nz : (n:ℝ) ≠ 0 := by linarith
  have pred : (n:ℝ)-1 ≠ 0 := by linarith
  have mass : (∑ i, a i) = n * rate := by dsimp [rate]; field_simp [nz]
  have avg : mean = c + b*rate := by
    dsimp [mean]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [nz] <;> ring
  have term (i : Fin n) : (c + b*a i - mean)^2 =
      (b^2*(1-2*rate))*a i + b^2*rate^2 := by
    rw [avg]
    rcases binary i with h | h <;> rw [h] <;> ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, mass]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [nz, pred] <;> ring

theorem scoreCorrect (p q m1 m0 f1 f0 : ℝ) (hq : 0 < q) (hu : q < 1)
    (correct : p = q ∨ (m1 = f1 ∧ m0 = f0)) :
    f1 + p * (m1-f1)/q - (f0 + (1-p)*(m0-f0)/(1-q)) = m1-m0 := by
  apply sub_eq_zero.mp
  rw [scoreBias p q m1 m0 f1 f0 hq hu]
  rcases correct with h | ⟨h, h'⟩
  · simp [h]
  · simp [h, h']

/-- Perturb both nuisance fits about the truth along arbitrary directions.
The exact conditional bias has a factor of the squared step size. -/
theorem scorePerturbation (p m1 m0 dp d1 d0 t : ℝ)
    (lo : 0 < p+t*dp) (hi : p+t*dp < 1) :
    let q := p+t*dp
    let f1 := m1+t*d1
    let f0 := m0+t*d0
    (f1+p*(m1-f1)/q - (f0+(1-p)*(m0-f0)/(1-q))) - (m1-m0) =
      t^2 * dp * (d1/q + d0/(1-q)) := by
  dsimp only
  rw [scoreBias _ _ _ _ _ _ lo hi]
  ring

/-- For a finite baseline distribution, the absolute average bias is
bounded by the product of two weighted root mean square errors. The second
factor combines the two outcome errors using the working treatment odds. -/
theorem populationScoreBiasBound {I : Type*} [Fintype I]
    (w p q m1 m0 f1 f0 : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (lo : ∀ i, 0 < q i) (hi : ∀ i, q i < 1) :
    let err := fun i => (m1 i - f1 i) / q i + (m0 i - f0 i) / (1 - q i)
    |∑ i, w i * ((f1 i + p i * (m1 i-f1 i)/q i -
      (f0 i + (1-p i)*(m0 i-f0 i)/(1-q i))) - (m1 i-m0 i))| ≤
      Real.sqrt (∑ i, w i * (p i - q i)^2) * Real.sqrt (∑ i, w i * (err i)^2) := by
  intro err
  simp_rw [scoreBias _ _ _ _ _ _ (lo _) (hi _)]
  let a := fun i => Real.sqrt (w i) * |p i - q i|
  let b := fun i => Real.sqrt (w i) * |err i|
  calc
    _ ≤ ∑ i, |w i * ((p i - q i) * err i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, a i * b i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [a,b,abs_mul,abs_of_nonneg (hw i)]
      nlinarith only [congrArg (fun z => z * (|p i-q i| * |err i|)) (Real.sq_sqrt (hw i))]
    _ ≤ _ := by
      simpa only [a,b,mul_pow,Real.sq_sqrt (hw _),sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b

/-- The observed score evaluated at one participant's treatment and outcome. -/
noncomputable def observedScore (a y q f1 f0 : ℝ) : ℝ :=
  f1 - f0 + a * (y-f1)/q - (1-a)*(y-f0)/(1-q)

/-- Exact fitted-minus-oracle score decomposition on the realized sample.
Weights can represent the empirical mean. Nothing requires independent
training observations. The two residual sums need separate rate control. -/
theorem fittedScoreDecomposition {I : Type*} [Fintype I]
    (w a y p q m1 m0 f1 f0 : I → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (hq : ∀ i, 0 < q i ∧ q i < 1) :
    let err := fun i => (m1 i-f1 i)/q i + (m0 i-f0 i)/(1-q i)
    (∑ i, w i * observedScore (a i) (y i) (q i) (f1 i) (f0 i)) -
      (∑ i, w i * observedScore (a i) (y i) (p i) (m1 i) (m0 i)) =
    (∑ i, w i * ((p i-q i)*err i)) +
    (∑ i, w i * ((a i-p i)*err i)) +
    (∑ i, w i * (a i*(y i-m1 i)*(1/q i-1/p i) -
      (1-a i)*(y i-m0 i)*(1/(1-q i)-1/(1-p i)))) := by
  intro err
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [observedScore,err]
  field_simp [ne_of_gt (hp i).1, ne_of_gt (hq i).1,
    ne_of_gt (sub_pos.mpr (hp i).2), ne_of_gt (sub_pos.mpr (hq i).2)]
  ring

open MeasureTheory ProbabilityTheory

/-- Variance of the oracle score mean under pairwise independence and
common variance. Estimated scores using a common fit need a separate
argument for replacing the oracle mean. -/
theorem oracleScoreVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (score : Fin n → Ω → ℝ)
    (mom : ∀ i, MemLp (score i) 2 μ)
    (ind : Pairwise (fun i j => IndepFun (score i) (score j) μ))
    (v : ℝ) (common : ∀ i, variance (score i) μ = v) :
    variance ((n : ℝ)⁻¹ • (∑ i, score i)) μ = v / n := by
  rw [variance_smul, IndepFun.variance_sum (fun i _ => mom i) (fun _ _ _ _ h => ind h)]
  simp only [common, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  ring

/-- Finite-sample replacement bound for the standard deviations used in
the plug-in standard error. The two score vectors can depend on the same
data. Their means are specified by the two sample sum identities. -/
theorem fittedScoreSDBound {n : ℕ} (hn : 1 < n) (x y : Fin n → ℝ) (mx my : ℝ)
    (hx : ∑ i, x i = n * mx) (hy : ∑ i, y i = n * my) :
    |Real.sqrt (∑ i, (x i-mx)^2) / Real.sqrt (n-1 : ℝ) -
     Real.sqrt (∑ i, (y i-my)^2) / Real.sqrt (n-1 : ℝ)| ≤
     Real.sqrt (∑ i, (x i-y i)^2) / Real.sqrt (n-1 : ℝ) := by
  let a : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm (fun i => x i-mx)
  let b : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 _).symm (fun i => y i-my)
  have bound := abs_norm_sub_norm_le a b
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] at bound
  change |Real.sqrt (∑ i, (x i-mx)^2) - Real.sqrt (∑ i, (y i-my)^2)| ≤
    Real.sqrt (∑ i, ((x i-mx)-(y i-my))^2) at bound
  have expand (i : Fin n) : ((x i-mx)-(y i-my))^2 =
      (x i-y i)^2 - (x i-y i)*(2*(mx-my)) + (mx-my)^2 := by ring
  have loss : (∑ i, ((x i-mx)-(y i-my))^2) ≤ ∑ i, (x i-y i)^2 := by
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, hx, hy]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg (mx-my))]
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hd : 0 < Real.sqrt ((n : ℝ)-1) := Real.sqrt_pos.2 (sub_pos.2 (by exact_mod_cast hn))
  exact div_le_div_of_nonneg_right (bound.trans (Real.sqrt_le_sqrt loss)) hd.le

/-- Observed one-arm score stability, with the actual oracle residual
retained. The other arm follows by complementing the treatment indicator
and propensity. No independence of fits and observations is needed. -/
theorem armScoreStability (a y m f p q ε : ℝ) (positive : 0 < ε)
    (hp : ε ≤ p) (hq : ε ≤ q) (ha : a = 0 ∨ a = 1) :
    |(f + a*(y-f)/q) - (m + a*(y-m)/p)| ≤
      |f-m| * |1-a/q| + |y-m| * |p-q| / ε^2 := by
  have pp := positive.trans_le hp
  have pq := positive.trans_le hq
  have den : ε^2 ≤ p*q := by
    rw [sq]
    exact mul_le_mul hp hq positive.le pp.le
  have extra : 0 ≤ |y-m| * |p-q| / ε^2 := by positivity
  rcases ha with rfl | rfl
  · simpa using extra
  · have identity : (f + 1*(y-f)/q) - (m + 1*(y-m)/p) =
        (f-m)*(1-1/q) + (y-m)*(p-q)/(p*q) := by
        field_simp [pp.ne', pq.ne']; ring
    rw [identity]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_mul, abs_of_pos (mul_pos pp pq)]
    exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos positive) den) _

/-- Propagate errors in both arm scores to the reported sample SD divided
by sqrt(n). All terms use the same subjects, regardless of how fits were
obtained. Supply armScoreStability for each arm to bound nuisance effects. -/
theorem contrastSEStability {n : ℕ} (hn : 1 < n)
    (fit1 fit0 ref1 ref0 b1 b0 : Fin n → ℝ) (mf mr : ℝ)
    (treated : ∀ i, |fit1 i - ref1 i| ≤ b1 i)
    (control : ∀ i, |fit0 i - ref0 i| ≤ b0 i)
    (hf : ∑ i, (fit1 i - fit0 i) = n * mf)
    (hr : ∑ i, (ref1 i - ref0 i) = n * mr) :
    let se := fun (s : Fin n → ℝ) m =>
      Real.sqrt (∑ i, (s i - m)^2) / Real.sqrt (n-1 : ℝ) / Real.sqrt n
    |se (fun i => fit1 i - fit0 i) mf - se (fun i => ref1 i - ref0 i) mr| ≤
      Real.sqrt (∑ i, (b1 i + b0 i)^2) / Real.sqrt (n-1 : ℝ) / Real.sqrt n := by
  dsimp only
  rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (fittedScoreSDBound hn _ _ mf mr hf hr).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  have bound := (abs_sub _ _).trans (add_le_add (treated i) (control i))
  rw [show fit1 i - fit0 i - (ref1 i - ref0 i) =
      (fit1 i - ref1 i) - (fit0 i - ref0 i) by ring]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) bound 2

/-- Within each treatment arm, least squares makes the residual
orthogonal to each fitted feature. Subtracting any linear combination
of those features from the inverse weights leaves the correction unchanged. -/
theorem armCorrection {I J : Type*} [Fintype I] [Fintype J]
    (weight residual : I → ℝ) (feature : I → J → ℝ) (coef : J → ℝ)
    (normal : ∀ j, ∑ i, feature i j * residual i = 0) :
    (∑ i, weight i * residual i) =
      ∑ i, (weight i - ∑ j, coef j * feature i j) * residual i := by
  simp_rw [sub_mul, Finset.sum_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, normal, mul_zero, Finset.sum_const_zero, sub_zero]

/-- In the fitted-score decomposition, the product term and treatment
residual term combine into a residual from the working propensity.
The logistic score equations remove its feature-span component for the
raw fit; changing the probabilities contributes an explicit correction. -/
theorem propensityCalibration {I J : Type*} [Fintype I] [Fintype J]
    (a p raw q err : I → ℝ) (feature : I → J → ℝ) (coef : J → ℝ)
    (normal : ∀ j, ∑ i, feature i j * (a i - raw i) = 0) :
    (∑ i, (p i - q i) * err i) + (∑ i, (a i - p i) * err i) =
      (∑ i, (err i - ∑ j, coef j * feature i j) * (a i - raw i)) +
      (∑ i, (raw i - q i) * err i) := by
  rw [← armCorrection err (fun i => a i - raw i) feature coef normal,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Derivative of one observed AIPW score along a joint perturbation
of the two predicted means and the unclipped logistic linear predictor. -/
theorem observedScoreDerivative (a y d₁ d₀ dη t : ℝ) (m₁ m₀ q : ℝ → ℝ)
    (h₁ : HasDerivAt m₁ d₁ t) (h₀ : HasDerivAt m₀ d₀ t)
    (hq : HasDerivAt q (q t * (1-q t) * dη) t) (lo : 0 < q t) (hi : q t < 1) :
    HasDerivAt (fun s => m₁ s + a*(y-m₁ s)/q s -
      (m₀ s + (1-a)*(y-m₀ s)/(1-q s)))
      ((1-a/q t)*d₁ - (1-(1-a)/(1-q t))*d₀ -
        (a*(y-m₁ t)*(1-q t)/q t + (1-a)*(y-m₀ t)*q t/(1-q t))*dη) t := by
  have one := hasDerivAt_const t (1 : ℝ)
  have hY := hasDerivAt_const t y
  have first := h₁.add (((hY.sub h₁).const_mul a).div hq lo.ne')
  have second := h₀.add (((hY.sub h₀).const_mul (1-a)).div (one.sub hq) (sub_ne_zero.mpr hi.ne'))
  convert first.sub second using 1
  field_simp [lo.ne',sub_ne_zero.mpr hi.ne']
  <;> ring

open Filter Topology
theorem clippedObservedScoreDerivative (a y d₁ d₀ dη t lower upper : ℝ)
    (m₁ m₀ q : ℝ → ℝ) (h₁ : HasDerivAt m₁ d₁ t) (h₀ : HasDerivAt m₀ d₀ t)
    (hq : HasDerivAt q (q t * (1-q t) * dη) t)
    (lo : 0 < lower) (bounds : lower < upper) (hi : upper < 1)
    (awayLo : q t ≠ lower) (awayHi : q t ≠ upper) :
    let p := fun s => min (max (q s) lower) upper
    let slope := if lower < q t ∧ q t < upper then dη else 0
    HasDerivAt (fun s => m₁ s + a*(y-m₁ s)/p s - (m₀ s + (1-a)*(y-m₀ s)/(1-p s)))
      ((1-a/p t)*d₁ - (1-(1-a)/(1-p t))*d₀ -
        (a*(y-m₁ t)*(1-p t)/p t + (1-a)*(y-m₀ t)*p t/(1-p t))*slope) t := by
  intro p slope
  apply observedScoreDerivative a y d₁ d₀ slope t m₁ m₀ p h₁ h₀
  · rcases lt_or_gt_of_ne awayLo with low | above
    · have near := hq.continuousAt.eventually_lt (g := fun _ => lower) continuousAt_const low
      have eq : (fun _ : ℝ => lower) =ᶠ[𝓝 t] p := near.mono fun s hs => by
        simp [p,max_eq_right hs.le,min_eq_left bounds.le]
      simpa [slope,not_lt_of_ge low.le] using (hasDerivAt_const t lower).congr_of_eventuallyEq eq.symm
    · rcases lt_or_gt_of_ne awayHi with below | high
      · have nearL := (show ContinuousAt (fun _ : ℝ => lower) t from continuousAt_const).eventually_lt hq.continuousAt above
        have nearU := hq.continuousAt.eventually_lt (g := fun _ => upper) continuousAt_const below
        have eq : p =ᶠ[𝓝 t] q := (nearL.and nearU).mono fun s hs => by
          simp [p,max_eq_left hs.1.le,min_eq_left hs.2.le]
        simpa [slope,above,below,eq.eq_of_nhds] using hq.congr_of_eventuallyEq eq
      · have near := (show ContinuousAt (fun _ : ℝ => upper) t from continuousAt_const).eventually_lt hq.continuousAt high
        have eq : p =ᶠ[𝓝 t] fun _ => upper := near.mono fun s hs => by
          exact min_eq_right (hs.le.trans (le_max_left _ _))
        simpa [slope,not_lt_of_ge high.le] using (hasDerivAt_const t upper).congr_of_eventuallyEq eq
  · exact lt_min (lo.trans_le (le_max_right _ _)) (lo.trans bounds)
  · exact (min_le_right _ _).trans_lt hi

/-- At either clipping boundary, the inward derivative in the raw probability
is the ordinary score derivative and the outward derivative is zero. -/
theorem scoreAtClipBoundary (a y m₁ m₀ lower upper : ℝ)
    (lo : 0 < lower) (bounds : lower < upper) (hi : upper < 1) :
    let f := fun p => observedScore a y (min (max p lower) upper) m₁ m₀
    let slope := fun p => -(a*(y-m₁))/p^2 - (1-a)*(y-m₀)/(1-p)^2
    (∀ p ∈ Set.Icc lower upper, HasDerivWithinAt f (slope p) (Set.Icc lower upper) p) ∧
    HasDerivWithinAt f 0 (Set.Iic lower) lower ∧
    HasDerivWithinAt f 0 (Set.Ici upper) upper := by
  intro f slope
  have inside (p : ℝ) (h : p ∈ Set.Icc lower upper) :
      f p = observedScore a y p m₁ m₀ := by simp [f,max_eq_left h.1,min_eq_left h.2]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    have den := (lo.trans_le hp.1).ne'
    have other := (sub_pos.mpr (hp.2.trans_lt hi)).ne'
    have pos := (hasDerivAt_const p (a*(y-m₁))).div (hasDerivAt_id p) den
    have neg := (hasDerivAt_const p ((1-a)*(y-m₀))).div
      ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)) other
    have raw : HasDerivAt (fun z => observedScore a y z m₁ m₀) (slope p) p := by
      convert (((hasDerivAt_const p (m₁-m₀)).add pos).sub neg) using 1
      simp [slope,id]
    exact raw.hasDerivWithinAt.congr inside (inside p hp)
  · have eq (p : ℝ) (h : p ∈ Set.Iic lower) : f p = observedScore a y lower m₁ m₀ := by
      change p ≤ lower at h
      simp [f,max_eq_right h,min_eq_left bounds.le]
    exact (hasDerivWithinAt_const lower _ _).congr eq (eq lower (by simp))
  · have eq (p : ℝ) (h : p ∈ Set.Ici upper) : f p = observedScore a y upper m₁ m₀ := by
      change upper ≤ p at h
      simp [f,min_eq_right (h.trans (le_max_left _ _))]
    exact (hasDerivWithinAt_const upper _ _).congr eq (eq upper (by simp))

/-- A uniform margin around a fitted propensity vector makes clipping
inactive for every perturbation smaller than that margin at each row. -/
theorem clippingMargin {I : Type*} (p q : I → ℝ) (lower upper margin : ℝ)
    (low : ∀ i, lower + margin ≤ p i) (high : ∀ i, p i ≤ upper - margin)
    (near : ∀ i, |q i - p i| < margin) :
    ∀ i, lower < q i ∧ q i < upper ∧ min (max (q i) lower) upper = q i := by
  intro i
  obtain ⟨left,right⟩ := abs_lt.mp (near i)
  have hl : lower < q i := by linarith [low i]
  have hu : q i < upper := by linarith [high i]
  exact ⟨hl,hu,by rw [max_eq_left hl.le,min_eq_left hu.le]⟩

/-- The sample variance of the pseudovalues divided by n equals the
usual delete-one jackknife variance, for arbitrary leave-one-out refits. -/
theorem jackknifeRefitVariance {n : Nat} (hn : 1 < n) (estimate : ℝ)
    (leave : Fin n → ℝ) :
    let avg := (∑ i, leave i) / n
    let pseudo := fun i => n * estimate - (n-1 : ℝ) * leave i
    let center := (∑ i, pseudo i) / n
    (∑ i, (pseudo i - center)^2) / (n-1 : ℝ) / n =
      ((n-1 : ℝ)/n) * ∑ i, (leave i-avg)^2 := by
  intro avg pseudo center
  have pos : (1 : ℝ) < n := by exact_mod_cast hn
  have mean : center = n * estimate - (n-1 : ℝ)*avg := by
    dsimp [center,pseudo,avg]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt (lt_trans zero_lt_one pos)]
    <;> ring_nf
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have each (i) : (pseudo i - center)^2 = (n-1 : ℝ)^2 * (leave i-avg)^2 := by
    rw [mean]; dsimp [pseudo]; ring
  simp_rw [each, ← Finset.mul_sum]
  field_simp [ne_of_gt (lt_trans zero_lt_one pos),ne_of_gt (sub_pos.mpr pos)]
  <;> ring

/-- Conditional second moment of the oracle score around the population
effect under independent, zero-mean outcome noise of common variance v. -/
theorem oracleProfileSecondMoment (p gain target v : ℝ) (lo : 0 < p) (hi : p < 1) :
    p * ((gain-target)^2 + v/p^2) + (1-p)*((gain-target)^2 + v/(1-p)^2) =
      (gain-target)^2 + v/(p*(1-p)) := by
  field_simp [lo.ne', (sub_pos.mpr hi).ne']
  <;> ring

/-- With a constant working propensity and residuals centered in each arm,
AIPW equals the standardized regression contrast in the observed sample.
Arm-specific intercepts alone therefore give the crude difference. -/
theorem constantPropensityScoreSum {I : Type*} [Fintype I]
    (a y m₁ m₀ : I → ℝ) (q : ℝ)
    (treated : ∑ i, a i * (y i-m₁ i) = 0)
    (control : ∑ i, (1-a i) * (y i-m₀ i) = 0) :
    (∑ i, (m₁ i-m₀ i + a i*(y i-m₁ i)/q - (1-a i)*(y i-m₀ i)/(1-q))) =
      ∑ i, (m₁ i-m₀ i) := by
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, treated, control]
  simp

end CausalEconometrics.SmokingCessation
namespace CausalEconometrics.SmokingCessation

/-- The variance cost of inverse weighting over balanced linear regression
weights, for one arm with homoskedastic errors and finite baseline profiles. -/
theorem balancedRegressionWeightGap {I K : Type*} [Fintype I] [Fintype K]
    (mass prob : I → ℝ) (x : I → K → ℝ) (b : K → ℝ)
    (positive : ∀ i, 0 < prob i)
    (balance : ∀ k, ∑ i, mass i * (1-prob i*(∑ j, b j*x i j))*x i k = 0) :
    let w := fun i => ∑ j, b j*x i j
    (∑ i, mass i / prob i) - (∑ i, mass i*prob i*(w i)^2) =
      ∑ i, mass i*prob i*(1/prob i-w i)^2 := by
  intro w
  have orth : ∑ i, mass i*(1-prob i*w i)*w i = 0 := by
    conv_lhs => arg 2; ext i; rhs; change ∑ j, b j*x i j
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [show ∀ i, mass i*(1-prob i*w i)*(b j*x i j) =
      b j*(mass i*(1-prob i*w i)*x i j) by intro i; ring]
    rw [← Finset.mul_sum, balance j, mul_zero]
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, (mass i*prob i*(1/prob i-w i)^2 + 2*(mass i*(1-prob i*w i)*w i)) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(positive i).ne']
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, orth]; ring
end CausalEconometrics.SmokingCessation
namespace CausalEconometrics.SmokingCessation

/-- Eliminate the coefficient derivative from a standardized regression
mean using the differentiated normal equations and the balancing equations. -/
theorem regressionMeanFitDerivative {K : Type*} [Fintype K]
    (gram : K → K → ℝ) (meanX dual delta forcing : K → ℝ)
    (balance : ∀ j, ∑ k, dual k * gram k j = meanX j)
    (normal : ∀ k, ∑ j, gram k j * delta j = forcing k) :
    ∑ j, meanX j * delta j = ∑ k, dual k * forcing k := by
  simp_rw [← balance, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, normal]
end CausalEconometrics.SmokingCessation
namespace CausalEconometrics.SmokingCessation
/-- For a correct interior propensity, the mean slope in the logistic
predictor cancels the covariance with the treatment score A-p. Here
r1 and r0 are the true minus working outcome means in the two arms. -/
theorem logisticSlopeCovariance (p gain r1 r0 : ℝ) (hp : 0 < p) (hu : p < 1) :
    p * (gain + r1/p) * (1-p) + (1-p)*(gain-r0/(1-p))*(-p) =
      p*(1-p)*(p*r1/p^2 + (1-p)*r0/(1-p)^2) := by
  field_simp [hp.ne', (sub_pos.mpr hu).ne']
  <;> ring

/-- Complete the two observed arm means with missing fractions r1 and r0.
If each missing mean is within B of its observed arm mean, every contrast
in the displayed interval is attainable, including its endpoints. -/
theorem missingOutcomeContrastRange (m1 m0 r1 r0 B d : ℝ)
    (h1 : 0 ≤ r1) (h0 : 0 ≤ r0) (bound : 0 ≤ B) :
    (∃ u v : ℝ, |u-m1| ≤ B ∧ |v-m0| ≤ B ∧
      d = (1-r1)*m1 + r1*u - ((1-r0)*m0+r0*v)) ↔
      |d-(m1-m0)| ≤ (r1+r0)*B := by
  constructor
  · rintro ⟨u,v,hu,hv,rfl⟩
    have eqn : (1-r1)*m1+r1*u-((1-r0)*m0+r0*v)-(m1-m0) =
        r1*(u-m1)-r0*(v-m0) := by ring
    rw [eqn]
    calc
      _ ≤ _ := abs_sub _ _
      _ ≤ (r1+r0)*B := by
        rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_nonneg h0,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hu h1) (mul_le_mul_of_nonneg_left hv h0)
  · intro h
    by_cases zero : r1+r0=0
    · rw [zero,zero_mul,abs_nonpos_iff,sub_eq_zero] at h
      exact ⟨m1,m0,by simpa,by simpa,by rw [h]; ring⟩
    · let shift := (d-(m1-m0))/(r1+r0)
      have hs : |shift| ≤ B := by
        rw [abs_div,abs_of_nonneg (add_nonneg h1 h0),div_le_iff₀ (lt_of_le_of_ne (add_nonneg h1 h0) (Ne.symm zero))]
        simpa [mul_comm] using h
      refine ⟨m1+shift,m0-shift,by simpa using hs,by simpa using hs,?_⟩
      dsimp [shift]
      field_simp
      ring


/-- Sharp sensitivity radius for a standardized contrast when each
profile's two missing-versus-observed mean shifts lie in [-B,B]. -/
theorem standardizedMissingRadius {I : Type*} [Fintype I] (w r1 r0 : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∀ i, 0 ≤ r1 i) (h0 : ∀ i, 0 ≤ r0 i)
    (B : ℝ) :
    let shift := fun (u v : I → ℝ) => ∑ i, w i * (r1 i*u i-r0 i*v i)
    let radius := ∑ i, w i*((r1 i+r0 i)*B)
    (∀ u v, (∀ i, |u i| ≤ B) → (∀ i, |v i| ≤ B) → |shift u v| ≤ radius) ∧
    shift (fun _ => B) (fun _ => -B) = radius ∧
    shift (fun _ => -B) (fun _ => B) = -radius := by
  intro shift radius
  refine ⟨?_,?_,?_⟩
  · intro u v hu hv
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (hw i)]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (h1 i),abs_of_nonneg (h0 i),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu i) (h1 i))
      (mul_le_mul_of_nonneg_left (hv i) (h0 i))
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · unfold shift radius
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

end CausalEconometrics.SmokingCessation
