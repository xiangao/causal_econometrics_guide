import Mathlib

namespace CausalEconometrics.SurvivalEffects
open MeasureTheory Set

/-- Equation 2 for a nonnegative event time; only the restricted time
must be integrable. The open integration endpoints have zero length. -/
theorem restrictedMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Ω → ℝ) (τ : ℝ) (ht : 0 ≤ τ) (hn : ∀ᵐ x ∂μ, 0 ≤ T x)
    (hi : Integrable (fun x => min (T x) τ) μ) :
    (∫ x, min (T x) τ ∂μ) = ∫ t in Ioo 0 τ, μ.real {x | t < T x} := by
  have nn : 0 ≤ᵐ[μ] fun x => min (T x) τ := by
    filter_upwards [hn] with x hx
    exact le_min hx ht
  rw [hi.integral_eq_integral_meas_lt nn]
  have cut (t : ℝ) : μ.real {x | t < min (T x) τ} =
      (Iio τ).indicator (fun s => μ.real {x | s < T x}) t := by
    by_cases h : t < τ
    · simp [lt_min_iff, h, indicator_of_mem (show t ∈ Iio τ from h)]
    · simp [lt_min_iff, h, indicator_of_not_mem (show t ∉ Iio τ from h)]
  simp_rw [cut]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]

/-- Fixed-horizon IPTW × IPCW in one arm. Each complete-data history has
regimen mass p, treatment probability a, and probability g of observing
its horizon outcome. w is the actual treatment weight, possibly capped.
Independent censoring supplies the observed mass p*a*g. -/
theorem horizonWeightedRisk {H : Type*} [Fintype H] (p a g w event : H → ℝ)
    (positive : ∀ h, p h ≠ 0 → 0 < g h) :
    (∑ h, (p h*a h*g h)*(w h/g h)*event h) /
        (∑ h, (p h*a h*g h)*(w h/g h)) =
    (∑ h, p h*(a h*w h)*event h) / (∑ h, p h*(a h*w h)) := by
  have cancel (h : H) : p h*a h*g h*(w h/g h) = p h*(a h*w h) := by
    by_cases hz : p h = 0
    · simp [hz]
    · field_simp [(positive h hz).ne']
      <;> ring
  simp_rw [cancel]

/-- Each interval records true conditional survival, working survival, and
the true/working ratio for the treatment-and-censoring observation weight.
The augmented risk correction weights each hazard discrepancy by true
survival before the interval and working survival after it. -/
structure SurvivalInterval where
  truth : ℝ
  working : ℝ
  ratio : ℝ

noncomputable def riskCorrection : List SurvivalInterval → ℝ
  | [] => 0
  | t :: ts => t.ratio * (t.working-t.truth) * (ts.map SurvivalInterval.working).prod +
      t.truth * riskCorrection ts

/-- Population double robustness for an augmented finite-grid failure risk
within a covariate stratum, given the conditional observation ratios. -/
theorem gridAugmentedRisk (ts : List SurvivalInterval)
    (correct : ∀ t ∈ ts, t.working = t.truth ∨ t.ratio = 1) :
    1 - (ts.map SurvivalInterval.working).prod + riskCorrection ts =
    1 - (ts.map SurvivalInterval.truth).prod := by
  induction ts with
  | nil => simp [riskCorrection]
  | cons t ts ih =>
    have tail := ih (fun j hj => correct j (List.mem_cons_of_mem _ hj))
    have step := correct t (List.mem_cons_self)
    simp only [List.map_cons, List.prod_cons, riskCorrection]
    rcases step with h | h <;> rw [h] <;> nlinarith [congrArg (fun z : ℝ => t.truth*z) tail]

/-- Population augmentation for differentiable survival curves in one
stratum. Differentiating the true-to-working survival ratio telescopes
the integrated hazard discrepancy. -/
theorem smoothAugmentedRisk (S W hazard working ratio : ℝ → ℝ) (τ : ℝ)
    (S0 : S 0 = 1) (W0 : W 0 = 1) (endpos : W τ ≠ 0)
    (positive : ∀ t ∈ uIcc 0 τ, W t ≠ 0)
    (truth : ∀ t ∈ uIcc 0 τ, HasDerivAt S (-hazard t * S t) t)
    (fit : ∀ t ∈ uIcc 0 τ, HasDerivAt W (-working t * W t) t)
    (correct : ∀ t ∈ uIcc 0 τ, ratio t = 1 ∨ hazard t = working t)
    (finite : IntervalIntegrable (fun t => ratio t*(S t/W t)*(hazard t-working t)) volume 0 τ) :
    1-W τ + W τ*(∫ t in (0:ℝ)..τ, ratio t*(S t/W t)*(hazard t-working t)) = 1-S τ := by
  have deriv (t : ℝ) (ht : t ∈ uIcc 0 τ) :
      HasDerivAt (fun x => -(S x/W x)) (ratio t*(S t/W t)*(hazard t-working t)) t := by
    convert ((truth t ht).div (fit t ht) (positive t ht)).neg using 1
    rcases correct t ht with h | h <;> rw [h] <;> field_simp [positive t ht] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt deriv finite, S0, W0]
  field_simp [endpos]
  <;> ring

/-- Within an arm and covariate stratum, conditional independence gives
the product law of event and censoring times. Integrating out censoring
gives its survival factor for any integrable marked event contribution.
An event tied with censoring counts as observed. -/
theorem observedEventMoment (T C : Measure ℝ) [IsProbabilityMeasure T] [IsProbabilityMeasure C]
    (mark : ℝ → ℝ)
    (hi : Integrable (fun z : ℝ × ℝ => if z.1 ≤ z.2 then mark z.1 else 0) (T.prod C)) :
    (∫ z : ℝ × ℝ, (if z.1 ≤ z.2 then mark z.1 else 0) ∂T.prod C) =
      ∫ t, C.real (Ici t) * mark t ∂T := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with t
  exact integral_indicator_const (μ := C) (mark t) measurableSet_Ici

/-- The population at-risk probability factors at the same threshold,
including ties in both survival probabilities. -/
theorem observedRiskSet (T C : Measure ℝ) [IsProbabilityMeasure T] [IsProbabilityMeasure C]
    (t : ℝ) : (T.prod C).real ((Ici t) ×ˢ (Ici t)) = T.real (Ici t) * C.real (Ici t) := by
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/-- Variance of the risk contrast from paired, already sample-scaled
influence contributions as stored by riskRegression. -/
theorem pairedRiskVariance {I : Type*} [Fintype I] (treated control : I → ℝ) :
    (∑ i, (treated i-control i)^2) =
      (∑ i, (treated i)^2) + (∑ i, (control i)^2) - 2*∑ i, treated i*control i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- In the hazard-ratio interpretation section, the marginal hazard
averages stratum hazards with weights proportional to surviving mass. -/
theorem mixtureHazard {I : Type*} [Fintype I] (p h : I → ℝ) (S : I → ℝ → ℝ) (t : ℝ)
    (slope : ∀ i, HasDerivAt (S i) (-(h i * S i t)) t)
    (atRisk : 0 < ∑ i, p i * S i t) :
    -deriv (fun u => ∑ i, p i * S i u) t / (∑ i, p i * S i t) =
      ∑ i, (p i * S i t / (∑ j, p j * S j t)) * h i := by
  have d := HasDerivAt.sum (u := Finset.univ) (fun i _ => (slope i).const_mul (p i))
  rw [d.deriv]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- With equally prevalent exponential strata of rates 1 and 101, halving
both rates can increase the marginal hazard. Each arm's high-to-low
surviving mass ratio is the exponential of minus its rate gap times t. -/
theorem exponentialMixtureReversal :
    let t : ℝ := Real.log 16 / 50
    let pooled := fun (lo hi : ℝ) =>
      (lo + hi * Real.exp (-(hi-lo)*t)) / (1 + Real.exp (-(hi-lo)*t))
    pooled 1 101 = 357/257 ∧ pooled (1/2) (101/2) = 117/34 ∧
      pooled 1 101 < pooled (1/2) (101/2) := by
  dsimp only
  have e := Real.exp_log (by norm_num : (0 : ℝ) < 16)
  have a : Real.exp (-(101-1)*(Real.log 16/50)) = 1/256 := by
    rw [show -(101-1)*(Real.log 16/50) = -(Real.log 16 + Real.log 16) by ring,
      Real.exp_neg, Real.exp_add, e]
    norm_num
  have b : Real.exp (-(101/2-1/2)*(Real.log 16/50)) = 1/16 := by
    rw [show -(101/2-1/2)*(Real.log 16/50) = -Real.log 16 by ring, Real.exp_neg, e]
    norm_num
  rw [a, b]
  norm_num

/-- For the fixed-horizon Hájek risk, mix the current distribution with
a point observation of event status y and combined arm weight w. Hold
the treatment and censoring weight functions fixed along the path. -/
theorem hajekRiskInfluence (num den w y : ℝ) (positive : 0 < den) :
    HasDerivAt (fun ε : ℝ => (num + ε*(w*y-num))/(den + ε*(w-den)))
      (w*(y-num/den)/den) 0 := by
  have n := (hasDerivAt_const (0 : ℝ) num).add ((hasDerivAt_id (0 : ℝ)).mul_const (w*y-num))
  have d := (hasDerivAt_const (0 : ℝ) den).add ((hasDerivAt_id (0 : ℝ)).mul_const (w-den))
  have quot := n.div d (by simpa using positive.ne')
  convert quot using 1 <;> simp [id] <;> field_simp [positive.ne'] <;> ring

/-- Allow each subject's full weight, including its sampling mass,
to change along a differentiable refitting path. -/
theorem refittedRiskDerivative {I : Type*} [Fintype I]
    (w : I → ℝ → ℝ) (slope y : I → ℝ) (dw : ∀ i, HasDerivAt (w i) (slope i) 0)
    (den : (∑ i, w i 0) ≠ 0) :
    let risk := (∑ i, w i 0 * y i)/(∑ i, w i 0)
    HasDerivAt (fun t => (∑ i, w i t*y i)/(∑ i, w i t))
      ((∑ i, slope i*(y i-risk))/(∑ i, w i 0)) 0 := by
  intro risk
  have num := HasDerivAt.sum (u := Finset.univ) (fun i _ => (dw i).mul_const (y i))
  have total := HasDerivAt.sum (u := Finset.univ) (fun i _ => dw i)
  apply (num.div total den).congr_deriv
  dsimp [risk]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp [den]
  ring

/-- For an observed event or a subject still followed at the horizon,
the Cox inverse censoring survival is exp(H * exp(lp)). Its derivative
includes changes in both the baseline cumulative hazard and the fitted
linear predictor, evaluated at the subject's relevant follow-up time. -/
theorem coxCensorWeightDerivative (H lp : ℝ → ℝ) (dH dlp : ℝ)
    (base : HasDerivAt H dH 0) (predictor : HasDerivAt lp dlp 0) :
    HasDerivAt (fun t => Real.exp (H t * Real.exp (lp t)))
      (Real.exp (H 0 * Real.exp (lp 0)) * Real.exp (lp 0) * (dH + H 0 * dlp)) 0 := by
  apply (base.mul predictor.exp).exp.congr_deriv
  ring

/-- Up to the five-year horizon the chapter has no tied censoring
events. Each baseline hazard increment divides the weighted censoring
event count by the weighted sum of exponentiated predictors at risk. -/
theorem baselineHazardDerivative {J : Type*} [Fintype J]
    (events risk : J → ℝ → ℝ) (de dr : J → ℝ)
    (he : ∀ j, HasDerivAt (events j) (de j) 0)
    (hr : ∀ j, HasDerivAt (risk j) (dr j) 0) (nz : ∀ j, risk j 0 ≠ 0) :
    HasDerivAt (fun t => ∑ j, events j t / risk j t)
      (∑ j, (de j - (events j 0 / risk j 0) * dr j) / risk j 0) 0 := by
  apply HasDerivAt.sum
  intro j _
  apply ((he j).div (hr j) (nz j)).congr_deriv
  field_simp [nz j]
  ring_nf
  simp

/-- Differentiating the pooled cap in the five-year risk. Away from a
tie, each capped treatment weight follows whichever of the raw weight
and cutoff is smaller at the fitted sample. -/
theorem cappedWeightDerivative (raw cap : ℝ → ℝ) (dr dc : ℝ)
    (hr : HasDerivAt raw dr 0) (hc : HasDerivAt cap dc 0) (apart : raw 0 ≠ cap 0) :
    HasDerivAt (fun t => min (raw t) (cap t)) (if raw 0 < cap 0 then dr else dc) 0 := by
  rcases lt_or_gt_of_ne apart with h | h
  · rw [if_pos h]
    apply hr.congr_of_eventuallyEq
    filter_upwards [hr.continuousAt.eventually_lt hc.continuousAt h] with t ht
    exact min_eq_left ht.le
  · rw [if_neg h.not_lt]
    apply hc.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_lt hr.continuousAt h] with t ht
    exact min_eq_right ht.le

/-- For delete-one estimates, centering their jackknife pseudovalues
and dividing the sample variance by n gives the usual delete-one
variance. The full-sample estimate cancels from the centered values. -/
theorem jackknifeRiskVariance {I : Type*} [Fintype I] (full : ℝ) (leave : I → ℝ)
    (enough : 1 < (Fintype.card I : ℝ)) :
    let n : ℝ := Fintype.card I
    let avg := (∑ i, leave i)/n
    let pseudo := fun i => n*full-(n-1)*leave i
    let center := (∑ i, pseudo i)/n
    (∑ i, (pseudo i-center)^2)/(n*(n-1)) =
      ((n-1)/n)*(∑ i, (leave i-avg)^2) := by
  intro n avg pseudo center
  have nz : n ≠ 0 := by dsimp [n]; linarith
  have n1 : n-1 ≠ 0 := by dsimp [n]; linarith
  have c : center = n*full-(n-1)*avg := by
    dsimp [center, pseudo, avg]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    change (n*(n*full)-(n-1)*_) / n = _
    field_simp [nz]
    ring
  have term (i : I) : (pseudo i-center)^2 = (n-1)^2*(leave i-avg)^2 := by
    rw [c]; dsimp [pseudo]; ring
  simp_rw [term]
  rw [← Finset.mul_sum]
  field_simp [nz,n1]
  ring

/-- With the propensity function fixed, contaminating the raw-weight
distribution at a point away from the quantile makes its indicator
locally constant. Differentiate the quantile defining equation along
a differentiable path at a cutoff of positive density. -/
theorem fixedScoreQuantileInfluence (F q : ℝ → ℝ) (density slope below τ : ℝ)
    (hf : HasDerivAt F density (q 0)) (hq : HasDerivAt q slope 0)
    (positive : 0 < density) (level : F (q 0) = τ)
    (root : (fun t : ℝ => (1-t)*F (q t)+t*below) =ᶠ[nhds 0] fun _ => τ) :
    slope = (τ-below)/density := by
  have calcD := (((hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id 0)).mul
    (hf.comp 0 hq)).add ((hasDerivAt_id (0 : ℝ)).mul_const below)
  have zero := calcD.unique ((hasDerivAt_const (0 : ℝ) τ).congr_of_eventuallyEq root)
  apply (eq_div_iff positive.ne').2
  simp [id, Function.comp_def, level] at zero
  linarith

/-- Sensitivity to the reporting horizon: the derivative of the RMST
contrast is the negative of the treated-minus-control cumulative risk gap. -/
theorem rmstHorizonDerivative (s₁ s₀ : ℝ → ℝ) (t : ℝ)
    (h₁ : Continuous s₁) (h₀ : Continuous s₀) :
    HasDerivAt (fun u => (∫ x in (0:ℝ)..u, s₁ x) - ∫ x in (0:ℝ)..u, s₀ x)
      (-((1-s₁ t)-(1-s₀ t))) t := by
  have arm (s : ℝ → ℝ) (h : Continuous s) :
      HasDerivAt (fun u => ∫ x in (0:ℝ)..u, s x) (s t) t :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  convert (arm s₁ h₁).sub (arm s₀ h₀) using 1 <;> ring

/-- At an event/censoring tie the event is observed. If the event mass
is e, the excess expected contribution from using the post-jump censoring
survival is e times the censoring atom divided by post-jump survival. -/
theorem eventTieWeightGap (e atom after : ℝ) (ha : 0 < after)
    (hp : 0 < after + atom) :
    e * (after + atom) / after - e * (after + atom) / (after + atom) =
      e * atom / after := by
  field_simp [ha.ne', hp.ne']
  <;> ring

/-- Under proportional hazards, the absolute survival gain for a fixed
profile changes direction at a specific untreated cumulative hazard. -/
theorem survivalGainSlope (r H : ℝ) (pos : 0 < r) (protective : r < 1) :
    0 < deriv (fun h : ℝ => Real.exp (-r*h) - Real.exp (-h)) H ↔
      H < -Real.log r / (1-r) := by
  have d : HasDerivAt (fun h : ℝ => Real.exp (-r*h) - Real.exp (-h))
      (Real.exp (-r*H) * (-r) - Real.exp (-H) * (-1)) H := by
    convert (((hasDerivAt_id H).const_mul (-r)).exp.sub
      (hasDerivAt_id H).neg.exp) using 1 <;> simp
  rw [d.deriv, lt_div_iff₀ (sub_pos.mpr protective)]
  have eq : r * Real.exp (-r*H) = Real.exp (Real.log r - r*H) := by
    rw [Real.exp_sub, Real.exp_log pos, neg_mul, Real.exp_neg, div_eq_mul_inv]
  have order := Real.exp_lt_exp (x := Real.log r - r*H) (y := -H)
  rw [← eq] at order
  constructor
  · intro h
    have := order.mp (by linarith)
    linarith
  · intro h
    have := order.mpr (by linarith)
    linarith

/-- With no censoring before the horizon, a weighted Kaplan–Meier product
telescopes to the remaining fraction of baseline weight. Each list element
is the total event weight at one distinct time, allowing tied events. -/
theorem weightedKaplanMeierUncensored (events : List ℝ) (initial : ℝ)
    (nonnegative : ∀ d ∈ events, 0 ≤ d) (positive : events.sum < initial) :
    (events.foldl (fun state d => (state.1 - d, state.2 * (1 - d/state.1)))
      (initial, (1 : ℝ))).2 = (initial - events.sum)/initial := by
  suffices gen : ∀ (ds : List ℝ) (r s : ℝ), (∀ d ∈ ds, 0 ≤ d) → ds.sum < r →
      (ds.foldl (fun state d => (state.1-d, state.2*(1-d/state.1))) (r,s)).2 =
        s*((r-ds.sum)/r) by simpa using gen events initial 1 nonnegative positive
  intro ds
  induction ds with
  | nil =>
    intro r s _ hr
    simp only [List.sum_nil] at hr
    simp [hr.ne']
  | cons d ds ih =>
    intro r s hn hr
    simp only [List.sum_cons] at hr ⊢
    have tailNonneg : ∀ x ∈ ds, 0 ≤ x := fun x hx => hn x (List.mem_cons_of_mem _ hx)
    have tailSum : 0 ≤ ds.sum := List.sum_nonneg tailNonneg
    have hd := hn d (List.mem_cons_self ..)
    have rem : 0 < r-d := by linarith
    have pos : 0 < r := by linarith
    rw [List.foldl_cons, ih _ _ tailNonneg (by linarith)]
    field_simp [rem.ne', pos.ne']
    <;> ring

end CausalEconometrics.SurvivalEffects
