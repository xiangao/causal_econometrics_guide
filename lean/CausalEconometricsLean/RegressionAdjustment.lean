import Mathlib
import CausalEconometricsLean.SmokingCessation

namespace CausalEconometrics.RegressionAdjustment

/-- Average fitted contrast for two affine arm regressions. Choose weights
on treated units for ATT or the full target sample for ATE. -/
theorem averageContrast {ι : Type*} [Fintype ι] {E : Type*} [AddCommGroup E]
    [Module ℝ E] (w : ι → ℝ) (x : ι → E) (h : ∑ i, w i = 1)
    (a b : ℝ) (f g : E →ₗ[ℝ] ℝ) :
    (∑ i, w i * ((a + f (x i)) - (b + g (x i)))) =
      (a + f (∑ i, w i • x i)) - (b + g (∑ i, w i • x i)) := by
  simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [mul_sub, mul_add]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, h, one_mul, one_mul]

/-- In arm-specific coordinates a fully interacted weighted least-squares
objective separates. The characterization includes nonunique minimizers. -/
theorem interactedMinimizers {B : Type*} [AddCommGroup B]
    (ctrl trt : B → ℝ) (b delta : B) :
    (∀ a d, ctrl b + trt (b+delta) ≤ ctrl a + trt (a+d)) ↔
    (∀ a, ctrl b ≤ ctrl a) ∧ (∀ c, trt (b+delta) ≤ trt c) := by
  constructor
  · intro h
    constructor
    · intro a
      have H := h a (b+delta-a)
      simpa [add_sub_cancel_left, add_sub_cancel, add_comm, add_left_comm, add_assoc] using H
    · intro c
      have H := h b (c-b)
      simpa [add_comm, add_left_comm, add_assoc] using H
  · rintro ⟨h₀,h₁⟩ a d
    exact add_le_add (h₀ a) (h₁ (a+d))

/-- An arm fit with a freely estimated intercept minimizes the loss over
all constant shifts. Its weighted residual total therefore vanishes. -/
theorem weightedIntercept {I : Type*} [Fintype I] (w r : I → ℝ)
    (pos : 0 < ∑ i, w i)
    (fit : ∀ d : ℝ, ∑ i, w i*(r i)^2 ≤ ∑ i, w i*(r i-d)^2) :
    ∑ i, w i*r i = 0 := by
  let d := (∑ i, w i*r i)/(∑ i, w i)
  have eq : (∑ i, w i)*d = ∑ i, w i*r i := by
    dsimp [d]; field_simp
  have h := fit d
  have expansion (i : I) : w i*(r i-d)^2 =
      w i*(r i)^2 - (w i*r i)*(2*d) + w i*d^2 := by ring
  simp_rw [expansion] at h
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at h
  rw [← eq] at h ⊢
  have zero : d = 0 := by
    by_contra hn
    nlinarith [mul_pos pos (sq_pos_of_ne_zero hn)]
  rw [zero, mul_zero]

/-- With the arm's inverse weights in its WLS fit, the empirical AIPW
total using those predictions equals their standardization total. -/
theorem ipwraScoreTotal {I : Type*} [Fintype I] (w r pred : I → ℝ)
    (pos : 0 < ∑ i, w i)
    (fit : ∀ d : ℝ, ∑ i, w i*(r i)^2 ≤ ∑ i, w i*(r i-d)^2) :
    (∑ i, (pred i + w i*r i)) = ∑ i, pred i := by
  rw [Finset.sum_add_distrib, weightedIntercept w r pos fit, add_zero]

/-- Population arm fit for finite covariate strata. After conditioning on
the stratum, the outcome variance term in squared loss is constant in the
fit. The effective loss weight is stratum mass times true arm probability
divided by working arm probability. -/
theorem ipwraPopulationBias {I : Type*} [Fintype I] (mass p q m f : I → ℝ)
    (positive : 0 < ∑ i, mass i * (p i / q i))
    (fit : ∀ d : ℝ, ∑ i, mass i*(p i/q i)*(m i-f i)^2 ≤
      ∑ i, mass i*(p i/q i)*(m i-f i-d)^2) :
    (∑ i, mass i * f i) - (∑ i, mass i * m i) =
      ∑ i, mass i * (p i/q i-1) * (m i-f i) := by
  have zero := weightedIntercept (fun i => mass i * (p i / q i))
    (fun i => m i-f i) positive fit
  rw [← Finset.sum_sub_distrib, ← zero_add (∑ i, (mass i*f i - mass i*m i)), ← zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem ipwraPopulationCorrect {I : Type*} [Fintype I] (mass p q m f : I → ℝ)
    (overlap : ∀ i, 0 < q i) (positive : 0 < ∑ i, mass i*(p i/q i))
    (fit : ∀ d : ℝ, ∑ i, mass i*(p i/q i)*(m i-f i)^2 ≤
      ∑ i, mass i*(p i/q i)*(m i-f i-d)^2)
    (correct : p = q ∨ f = m) : (∑ i, mass i*f i) = ∑ i, mass i*m i := by
  apply sub_eq_zero.mp
  rw [ipwraPopulationBias mass p q m f positive fit]
  rcases correct with rfl | rfl
  · simp [div_self (overlap _).ne']
  · simp

open Filter Topology

/-- Pathwise finite-stratum consistency. Arm frequencies and outcome
totals are divided by the full sample size, so an empty sample cell needs
no conditional sample mean. The weighted intercept equation passes to the
limit even when the two nuisance fits use the same participants. -/
theorem ipwraStandardizationLimit {I : Type*} [Fintype I]
    (freq arm total prop pred : ℕ → I → ℝ) (mass p m q f : I → ℝ)
    (freqLim : ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (mass i)))
    (armLim : ∀ i, Tendsto (fun n => arm n i) atTop (𝓝 (mass i*p i)))
    (totalLim : ∀ i, Tendsto (fun n => total n i) atTop (𝓝 (mass i*p i*m i)))
    (propLim : ∀ i, Tendsto (fun n => prop n i) atTop (𝓝 (q i)))
    (predLim : ∀ i, Tendsto (fun n => pred n i) atTop (𝓝 (f i)))
    (support : ∀ i, 0 < q i)
    (normal : ∀ᶠ n in atTop, ∑ i, (total n i-arm n i*pred n i)/prop n i = 0)
    (correct : p = q ∨ f = m) :
    Tendsto (fun n => ∑ i, freq n i * pred n i) atTop (𝓝 (∑ i, mass i*m i)) := by
  have limit := tendsto_finset_sum Finset.univ fun i _ => (freqLim i).mul (predLim i)
  suffices eq : (∑ i, mass i*f i) = ∑ i, mass i*m i by simpa only [eq] using limit
  rcases correct with rfl | rfl
  · have score := tendsto_finset_sum Finset.univ fun i _ =>
      ((totalLim i).sub ((armLim i).mul (predLim i))).div (propLim i) (support i).ne'
    have zero := tendsto_nhds_unique score (tendsto_const_nhds.congr' (normal.mono fun _ h => h.symm))
    have cancel (i : I) : (mass i*p i*m i-mass i*p i*f i)/p i =
        mass i*m i-mass i*f i := by field_simp [(support i).ne']; ring
    simp only [cancel,Finset.sum_sub_distrib] at zero
    linarith
  · rfl

/-- Convergence of the inverse-Gram weighted least-squares prediction at
any fixed feature vector. The normalized Gram and feature-outcome moments
may use estimated weights from the same sample. -/
theorem weightedPredictionLimit {J : Type*} [Fintype J] [DecidableEq J]
    (gram : ℕ → Matrix J J ℝ) (moment : ℕ → J → ℝ)
    (G : Matrix J J ℝ) (v x : J → ℝ)
    (hG : ∀ j k, Tendsto (fun n => gram n j k) atTop (𝓝 (G j k)))
    (hv : ∀ j, Tendsto (fun n => moment n j) atTop (𝓝 (v j)))
    (rank : G.det ≠ 0) :
    Tendsto (fun n => ∑ j, x j * (∑ k, (gram n)⁻¹ j k * moment n k))
      atTop (𝓝 (∑ j, x j * (∑ k, G⁻¹ j k * v k))) := by
  have matrices : Tendsto gram atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr (hG j)
  have inverse := (continuousAt_matrix_inv G (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ rank)).tendsto.comp matrices
  apply tendsto_finset_sum
  intro j _
  apply Filter.Tendsto.const_mul
  apply tendsto_finset_sum
  intro k _
  exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp inverse j)) k).mul (hv k)

/-- Apply with the arm frequency and a product of two features for a
Gram entry, or with the arm outcome total and one feature for the RHS. -/
theorem inverseWeightedMomentLimit {I : Type*} [Fintype I]
    (total prop : ℕ → I → ℝ) (t q feature : I → ℝ)
    (ht : ∀ i, Tendsto (fun n => total n i) atTop (𝓝 (t i)))
    (hq : ∀ i, Tendsto (fun n => prop n i) atTop (𝓝 (q i)))
    (support : ∀ i, 0 < q i) :
    Tendsto (fun n => ∑ i, feature i * (total n i / prop n i)) atTop
      (𝓝 (∑ i, feature i * (t i / q i))) :=
  tendsto_finset_sum _ fun i _ => ((ht i).div (hq i) (support i).ne').const_mul _

/-- Two finite logistic score solutions agree in every positive-mass
stratum. Collinear features may leave coefficients nonunique. -/
theorem propensityScoreUnique {I J : Type*} [Fintype I] [Fintype J]
    (mass : I → ℝ) (feature : I → J → ℝ) (b c : J → ℝ)
    (positive : ∀ i, 0 < mass i) (link : ℝ → ℝ) (mono : StrictMono link) :
    let eta := fun (coef : J → ℝ) i => ∑ j, coef j * feature i j
    (∀ j, ∑ i, feature i j * (mass i * (link (eta b i)-link (eta c i))) = 0) →
    ∀ i, eta b i = eta c i := by
  intro eta score
  let diff := fun i => mass i * (link (eta b i)-link (eta c i))
  have zero : ∑ i, (eta b i-eta c i)*diff i = 0 := by
    simp only [eta, ← Finset.sum_sub_distrib, ← sub_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, diff, score, mul_zero, Finset.sum_const_zero]
  have strict (i) (hne : eta b i ≠ eta c i) : 0 < (eta b i-eta c i)*diff i := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (mul_neg_of_pos_of_neg (positive i) (sub_neg.mpr (mono h)))
    · exact mul_pos (sub_pos.mpr h) (mul_pos (positive i) (sub_pos.mpr (mono h)))
  have nn i : 0 ≤ (eta b i-eta c i)*diff i := by
    by_cases h : eta b i = eta c i
    · simp [h]
    · exact (strict i h).le
  intro i
  by_contra h
  exact (strict i h).ne' ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp zero i (by simp))

/-- A logistic score solution controls the empirical squared predictor error
by the squared discrepancies between observed and true arm shares, weighted
by inverse profile mass. k is a lower secant slope on the fitted range. -/
theorem approximatePropensityRate {I J : Type*} [Fintype I] [Fintype J]
    (mass treated : I → ℝ) (feature : I → J → ℝ) (b c : J → ℝ)
    (link : ℝ → ℝ) (k : ℝ) (hk : 0 < k) (hm : ∀ i, 0 < mass i) :
    let eta := fun (coef : J → ℝ) i => ∑ j, coef j * feature i j
    let d := fun i => eta b i - eta c i
    let r := fun i => treated i - mass i * link (eta c i)
    (∀ i, k * d i ^ 2 ≤ d i * (link (eta b i) - link (eta c i))) →
    k^2 * (∑ i, mass i * d i^2) ≤ (∑ i, r i^2 / mass i) +
      2*k*(∑ j, (b j-c j)*(∑ i, feature i j*(mass i*link (eta b i)-treated i))) := by
  intro eta d r slope
  let u := fun i => mass i * link (eta b i) - treated i
  have orth : ∑ i, d i * u i = ∑ j, (b j-c j)*(∑ i, feature i j*u i) := by
    simp only [d, eta, ← Finset.sum_sub_distrib, ← sub_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, Finset.mul_sum]
  have bound (i) : k^2 * (mass i * d i^2) ≤
      r i^2 / mass i + 2*k*(d i*u i) := by
    have hmpos := hm i
    have h := mul_le_mul_of_nonneg_left (slope i) (show 0 ≤ 2*k*mass i by positivity)
    have sq := sq_nonneg (k*mass i*d i - r i)
    rw [← sub_le_iff_le_add, le_div_iff₀ (hm i)]
    dsimp [u, r] at *
    nlinarith [mul_le_mul_of_nonneg_right h (hm i).le]
  simpa [Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, orth] using
    Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)

/-- A logistic score solution controls the empirical squared predictor error
by the squared discrepancies between observed and true arm shares, weighted
by inverse profile mass. k is a lower secant slope on the fitted range. -/
theorem propensityPredictorRate {I J : Type*} [Fintype I] [Fintype J]
    (mass treated : I → ℝ) (feature : I → J → ℝ) (b c : J → ℝ)
    (link : ℝ → ℝ) (k : ℝ) (hk : 0 < k) (hm : ∀ i, 0 < mass i) :
    let eta := fun (coef : J → ℝ) i => ∑ j, coef j * feature i j
    let d := fun i => eta b i - eta c i
    let r := fun i => treated i - mass i * link (eta c i)
    (∀ i, k * d i ^ 2 ≤ d i * (link (eta b i) - link (eta c i))) →
    (∀ j, ∑ i, feature i j * (mass i * link (eta b i) - treated i) = 0) →
    k^2 * (∑ i, mass i * d i^2) ≤ ∑ i, r i^2 / mass i := by
  intro eta d r slope score
  dsimp [eta] at score
  simpa only [score, mul_zero, Finset.sum_const_zero, add_zero] using
    approximatePropensityRate mass treated feature b c link k hk hm slope

/-- For the arm-specific outcome regression, use observed arm-by-profile
frequencies and outcome totals divided by sample size. For a correctly
specified comparison coefficient, the RHS uses sums of true residuals. -/
theorem outcomePredictionRate {I J : Type*} [Fintype I] [Fintype J]
    (mass total : I → ℝ) (feature : I → J → ℝ) (b c : J → ℝ)
    (hm : ∀ i, 0 < mass i) :
    let eta := fun (coef : J → ℝ) i => ∑ j, coef j * feature i j
    (∀ j, ∑ i, feature i j * (mass i * eta b i - total i) = 0) →
    (∑ i, mass i * (eta b i - eta c i)^2) ≤
      ∑ i, (total i - mass i * eta c i)^2 / mass i := by
  intro eta score
  simpa using propensityPredictorRate mass total feature b c id 1 one_pos hm
    (fun i => by simp [sq]) score

/-- Transfer the observed-arm sum of squared linear prediction errors to
any target row represented by the arm's design rows. With the least-norm
representation the multiplier is the target's prediction leverage. -/
theorem targetPredictionBound {I J : Type*} [Fintype I] [Fintype J]
    (feature : I → J → ℝ) (target coefError : J → ℝ) (w : I → ℝ)
    (rep : ∀ j, target j = ∑ i, w i * feature i j) :
    (∑ j, target j * coefError j)^2 ≤
      (∑ i, w i^2) * ∑ i, (∑ j, feature i j * coefError j)^2 := by
  have h : (∑ j, target j * coefError j) =
      ∑ i, w i * ∑ j, feature i j * coefError j := by
    simp only [rep, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem logisticLinkStrict : StrictMono (fun t : ℝ => (1 + Real.exp (-t))⁻¹) := by
  intro x y h
  apply inv_lt_inv₀ (by positivity) (by positivity) |>.2
  simpa using Real.exp_lt_exp.mpr (neg_lt_neg h)

/-- A common bound on true and fitted log odds gives an explicit positive
lower secant slope for the logistic link in the predictor-rate inequality. -/
theorem logisticSecantBound (L x y : ℝ) (hx : |x| ≤ L) (hy : |y| ≤ L) :
    let k := Real.exp (-L) / (1 + Real.exp L)^2
    k * (x-y)^2 ≤ (x-y)*((1+Real.exp (-x))⁻¹ - (1+Real.exp (-y))⁻¹) := by
  intro k
  have ordered (a b : ℝ) (ha : |a| ≤ L) (hb : |b| ≤ L) (hab : a ≤ b) :
      k*(b-a) ≤ (1+Real.exp (-b))⁻¹ - (1+Real.exp (-a))⁻¹ := by
    have hden : (1+Real.exp (-a))*(1+Real.exp (-b)) ≤ (1+Real.exp L)^2 := by
      rw [sq]
      apply mul_le_mul <;> first | positivity | exact add_le_add_left (Real.exp_le_exp.mpr (by
        linarith [(abs_le.mp ha).1, (abs_le.mp hb).1])) _
    have hnum : Real.exp (-L)*(b-a) ≤ Real.exp (-a) - Real.exp (-b) := by
      have base := Real.add_one_le_exp (b-a)
      have prod := mul_le_mul_of_nonneg_left base (Real.exp_pos (-b)).le
      rw [← Real.exp_add, show -b+(b-a) = -a by ring] at prod
      have low := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg (abs_le.mp hb).2)) (sub_nonneg.mpr hab)
      linarith
    have ident : (1+Real.exp (-b))⁻¹ - (1+Real.exp (-a))⁻¹ =
        (Real.exp (-a)-Real.exp (-b))/((1+Real.exp (-a))*(1+Real.exp (-b))) := by
      field_simp <;> ring <;> simp
    rw [ident, le_div_iff₀ (by positivity)]
    calc
      _ ≤ k*(b-a)*(1+Real.exp L)^2 := mul_le_mul_of_nonneg_left hden (mul_nonneg (by dsimp [k]; positivity) (sub_nonneg.mpr hab))
      _ = Real.exp (-L)*(b-a) := by dsimp [k]; field_simp
      _ ≤ _ := hnum
  rcases le_total x y with h | h
  · nlinarith [mul_le_mul_of_nonneg_left (ordered x y hx hy h) (sub_nonneg.mpr h)]
  · nlinarith [mul_le_mul_of_nonneg_left (ordered y x hy hx h) (sub_nonneg.mpr h)]

/-- A finite subsequential coefficient limit must give the correct
probabilities under correct specification. Sample score residuals need
only approach zero. The index can enumerate a subsequence. -/
theorem propensityScoreLimit {I J : Type*} [Fintype I] [Fintype J]
    (mass : I → ℝ) (feature : I → J → ℝ) (truth limit : J → ℝ)
    (freq arm : ℕ → I → ℝ) (fit : ℕ → J → ℝ)
    (positive : ∀ i, 0 < mass i) (link : ℝ → ℝ)
    (cont : Continuous link) (mono : StrictMono link) :
    let eta := fun (b : J → ℝ) i => ∑ j, b j * feature i j
    (∀ j, Tendsto (fun n => fit n j) atTop (𝓝 (limit j))) →
    (∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (mass i))) →
    (∀ i, Tendsto (fun n => arm n i) atTop (𝓝 (mass i * link (eta truth i)))) →
    (∀ j, Tendsto (fun n => ∑ i, feature i j *
      (freq n i * link (eta (fit n) i) - arm n i)) atTop (𝓝 0)) →
    ∀ i, Tendsto (fun n => link (eta (fit n) i)) atTop (𝓝 (link (eta truth i))) := by
  intro eta coef counts treated score
  have pred i : Tendsto (fun n => link (eta (fit n) i)) atTop (𝓝 (link (eta limit i))) :=
    cont.continuousAt.tendsto.comp (tendsto_finset_sum _ fun j _ => (coef j).mul_const _)
  have eq := propensityScoreUnique mass feature limit truth positive link mono (by
    intro j
    have h := tendsto_finset_sum Finset.univ fun i _ =>
      ((((counts i).mul (pred i)).sub (treated i)).const_mul (feature i j))
    simpa only [mul_sub] using tendsto_nhds_unique h (score j))
  intro i
  have same : eta limit i = eta truth i := eq i
  simpa only [same] using pred i

/-- If each stratum contributes at least eps of each arm, a logistic
fit with loss no worse than the zero predictor has uniformly bounded
linear predictors. Masses use the full sample size as denominator. -/
theorem logisticPredictorBound {I : Type*} [Fintype I]
    (treated control eta : I → ℝ) (eps : ℝ) (he : 0 < eps)
    (ht : ∀ i, eps ≤ treated i) (hc : ∀ i, eps ≤ control i)
    (total : ∑ i, (treated i + control i) = 1)
    (fit : (∑ i, (treated i * Real.log (1 + Real.exp (-eta i)) +
      control i * Real.log (1 + Real.exp (eta i)))) ≤
      ∑ i, (treated i + control i) * Real.log 2) :
    ∀ i, |eta i| ≤ Real.log 2 / eps := by
  let soft := fun x : ℝ => Real.log (1 + Real.exp x)
  have nn x : 0 ≤ soft x := Real.log_nonneg (by linarith [Real.exp_pos x])
  have lower x : x ≤ soft x := by
    calc
      x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) (by linarith)
  let loss := fun i => treated i * soft (-eta i) + control i * soft (eta i)
  have pos i : 0 ≤ loss i := add_nonneg (mul_nonneg (he.le.trans (ht i)) (nn _))
    (mul_nonneg (he.le.trans (hc i)) (nn _))
  rw [← Finset.sum_mul, total, one_mul] at fit
  intro i
  have upper : loss i ≤ Real.log 2 :=
    (Finset.single_le_sum (f := loss) (fun j _ => pos j) (Finset.mem_univ i)).trans fit
  apply (le_div_iff₀ he).mpr
  change treated i * soft (-eta i) + control i * soft (eta i) ≤ _ at upper
  rcases le_total 0 (eta i) with h | h
  · rw [abs_of_nonneg h, mul_comm]
    exact (mul_le_mul (hc i) (lower _) h (he.le.trans (hc i))).trans
      (by linarith [mul_nonneg (he.le.trans (ht i)) (nn (-eta i))])
  · rw [abs_of_nonpos h, mul_comm]
    exact (mul_le_mul (ht i) (lower _) (neg_nonneg.mpr h) (he.le.trans (ht i))).trans
      (by linarith [mul_nonneg (he.le.trans (hc i)) (nn (eta i))])

/-- Under finite-stratum population overlap, converging empirical group
and treatment shares supply one eventual lower bound for both arms in
all strata, even if early samples have empty cells. -/
theorem eventualArmOverlap {I : Type*} [Fintype I] [Nonempty I]
    (freq arm : ℕ → I → ℝ) (mass p : I → ℝ) (positive : ∀ i, 0 < mass i)
    (overlap : ∀ i, 0 < p i ∧ p i < 1)
    (counts : ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (mass i)))
    (treated : ∀ i, Tendsto (fun n => arm n i) atTop (𝓝 (mass i*p i))) :
    ∃ eps > 0, ∀ᶠ n in atTop, ∀ i, eps ≤ arm n i ∧ eps ≤ freq n i-arm n i := by
  let lower := fun i => min (mass i*p i) (mass i-mass i*p i)
  have pos i : 0 < lower i := lt_min (mul_pos (positive i) (overlap i).1)
    (by nlinarith [mul_pos (positive i) (sub_pos.mpr (overlap i).2)])
  obtain ⟨j, _, smallest⟩ := Finset.exists_min_image Finset.univ lower Finset.univ_nonempty
  refine ⟨lower j / 2, by linarith [pos j], eventually_all.mpr fun i => ?_⟩
  have lt : lower j / 2 < lower i := lt_of_lt_of_le (by linarith [pos j]) (smallest i (by simp))
  have a := (treated i).eventually_const_lt (lt.trans_le (min_le_left _ _))
  have b := ((counts i).sub (treated i)).eventually_const_lt (lt.trans_le (min_le_right _ _))
  filter_upwards [a,b] with n ha hb using ⟨ha.le,hb.le⟩

/-- A limit of fitted predictor vectors stays in the feature space even
if a redundant parametrization gives divergent coefficient vectors. -/
theorem predictorLimitInDesign {I J : Type*} [Fintype I] [Fintype J]
    (feature : Matrix I J ℝ) (fit : ℕ → J → ℝ) (limit : I → ℝ)
    (conv : ∀ i, Tendsto (fun n => ∑ j, fit n j * feature i j) atTop (𝓝 (limit i))) :
    ∃ b : J → ℝ, ∀ i, (∑ j, b j * feature i j) = limit i := by
  have h : Tendsto (fun n => feature.mulVecLin (fit n)) atTop (𝓝 limit) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using conv i
  have mem := feature.mulVecLin.range.closed_of_finiteDimensional.mem_of_tendsto h
    (Eventually.of_forall fun n => ⟨fit n,rfl⟩)
  obtain ⟨b,hb⟩ := mem
  exact ⟨b, fun i => by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm]
                           using congrFun hb i⟩

theorem predictorScoreLimit {I J : Type*} [Fintype I] [Fintype J]
    (mass : I → ℝ) (feature : Matrix I J ℝ) (truth : J → ℝ) (limit : I → ℝ)
    (freq arm : ℕ → I → ℝ) (fit : ℕ → J → ℝ)
    (positive : ∀ i, 0 < mass i) (link : ℝ → ℝ)
    (cont : Continuous link) (mono : StrictMono link) :
    let eta := fun (b : J → ℝ) i => ∑ j, b j * feature i j
    (∀ i, Tendsto (fun n => eta (fit n) i) atTop (𝓝 (limit i))) →
    (∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (mass i))) →
    (∀ i, Tendsto (fun n => arm n i) atTop (𝓝 (mass i * link (eta truth i)))) →
    (∀ j, Tendsto (fun n => ∑ i, feature i j *
      (freq n i * link (eta (fit n) i) - arm n i)) atTop (𝓝 0)) →
    ∀ i, limit i = eta truth i := by
  intro eta conv counts treated score
  obtain ⟨b,hb⟩ := predictorLimitInDesign feature fit limit conv
  have eq := propensityScoreUnique mass feature b truth positive link mono (by
    intro j
    have h := tendsto_finset_sum Finset.univ fun i _ =>
      ((((counts i).mul (cont.continuousAt.tendsto.comp (conv i))).sub (treated i)).const_mul (feature i j))
    simpa only [hb,mul_sub] using tendsto_nhds_unique h (score j))
  exact fun i => (hb i).symm.trans (eq i)

/-- Whole-sequence identification of a bounded fit, without a rank
condition on features. logisticPredictorBound supplies the eventual box. -/
theorem boundedPropensityConsistency {I J : Type*} [Fintype I] [Fintype J]
    (mass : I → ℝ) (feature : Matrix I J ℝ) (truth : J → ℝ)
    (freq arm : ℕ → I → ℝ) (fit : ℕ → J → ℝ)
    (positive : ∀ i, 0 < mass i) (link : ℝ → ℝ)
    (cont : Continuous link) (mono : StrictMono link) :
    let eta := fun (b : J → ℝ) i => ∑ j, b j * feature i j
    (∃ B : ℝ, ∀ᶠ n in atTop, ∀ i, |eta (fit n) i| ≤ B) →
    (∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (mass i))) →
    (∀ i, Tendsto (fun n => arm n i) atTop (𝓝 (mass i * link (eta truth i)))) →
    (∀ j, Tendsto (fun n => ∑ i, feature i j *
      (freq n i * link (eta (fit n) i) - arm n i)) atTop (𝓝 0)) →
    ∀ i, Tendsto (fun n => link (eta (fit n) i)) atTop (𝓝 (link (eta truth i))) := by
  rintro eta ⟨B,bound⟩ counts treated score i
  apply cont.continuousAt.tendsto.comp
  apply tendsto_of_subseq_tendsto
  intro ns hn
  let low : I → ℝ := fun _ => -B
  let high : I → ℝ := fun _ => B
  have box : ∀ᶠ n in atTop, eta (fit (ns n)) ∈ Set.Icc low high := by
    filter_upwards [hn.eventually bound] with n h
    exact ⟨fun k => (abs_le.mp (h k)).1,fun k => (abs_le.mp (h k)).2⟩
  obtain ⟨v,_,ms,hm,hv⟩ := isCompact_Icc.tendsto_subseq' box.frequently
  have subseq := hn.comp hm.tendsto_atTop
  have eq := predictorScoreLimit mass feature truth v (freq ∘ ns ∘ ms) (arm ∘ ns ∘ ms)
    (fit ∘ ns ∘ ms) positive link cont mono (tendsto_pi_nhds.mp hv)
    (fun k => (counts k).comp subseq) (fun k => (treated k).comp subseq)
    (fun j => (score j).comp subseq)
  refine ⟨ms, ?_⟩
  have same : v i = eta truth i := eq i
  rw [← same]
  exact tendsto_pi_nhds.mp hv i

/-- The chapter's closed Wald interval contains the ATE exactly when
the studentized error falls between the two critical values. -/
theorem waldCoverageEvent (estimate target se z : ℝ) (positive : 0 < se) :
    target ∈ Set.Icc (estimate-z*se) (estimate+z*se) ↔
      (estimate-target)/se ∈ Set.Icc (-z) z := by
  simp only [Set.mem_Icc, le_div_iff₀ positive, div_le_iff₀ positive]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

open MeasureTheory Filter

/-- Bracket fitted Wald coverage by oracle probabilities, allowing error
in both the estimator and its standard error. Quantities use oracle units. -/
theorem fittedCoverageBracket {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (oracle fitted scale : Ω → ℝ) (z a b : ℝ) (hz : 0 ≤ z) :
    let fail := {ω | a < |fitted ω - oracle ω| ∨ b < |scale ω - 1|}
    let cover := {ω | |fitted ω| ≤ z * scale ω}
    μ.real {ω | |oracle ω| ≤ z*(1-b)-a} - μ.real fail ≤ μ.real cover ∧
      μ.real cover ≤ μ.real {ω | |oracle ω| ≤ z*(1+b)+a} + μ.real fail := by
  intro fail cover
  have transfer (ω) (h : ω ∉ fail) :
      (|oracle ω| ≤ z*(1-b)-a → ω ∈ cover) ∧
      (ω ∈ cover → |oracle ω| ≤ z*(1+b)+a) := by
    change ¬ (_ ∨ _) at h
    obtain ⟨h₁,h₂⟩ := not_or.mp h
    have e := le_of_not_gt h₁
    obtain ⟨lo,hi⟩ := abs_le.mp (le_of_not_gt h₂)
    have dist := abs_le.mp (le_trans (abs_abs_sub_abs_le_abs_sub (fitted ω) (oracle ω)) e)
    change (_ → |fitted ω| ≤ _) ∧ (|fitted ω| ≤ _ → _)
    constructor
    · intro hsmall
      linarith [mul_le_mul_of_nonneg_left (show 1-b ≤ scale ω by linarith) hz]
    · intro hin
      linarith [mul_le_mul_of_nonneg_left (show scale ω ≤ 1+b by linarith) hz]
  have lower : {ω | |oracle ω| ≤ z*(1-b)-a} ⊆ cover ∪ fail := by
    intro ω h
    by_cases bad : ω ∈ fail
    · exact Or.inr bad
    · exact Or.inl ((transfer ω bad).1 h)
  have upper : cover ⊆ {ω | |oracle ω| ≤ z*(1+b)+a} ∪ fail := by
    intro ω h
    by_cases bad : ω ∈ fail
    · exact Or.inr bad
    · exact Or.inl ((transfer ω bad).2 h)
  exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono lower).trans (measureReal_union_le _ _)),
    (measureReal_mono upper).trans (measureReal_union_le _ _)⟩

/-- Weak convergence of the studentized error implies convergence of
closed-interval coverage when the limiting law has no atoms. -/
theorem waldCoverageLimit (law : ℕ → ProbabilityMeasure ℝ) (limit : ProbabilityMeasure ℝ)
    [NoAtoms (limit : Measure ℝ)] (z : ℝ) (hz : 0 ≤ z)
    (conv : Tendsto law atTop (nhds limit)) :
    Tendsto (fun n => law n (Set.Icc (-z) z)) atTop (nhds (limit (Set.Icc (-z) z))) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto conv
  rw [frontier_Icc (by linarith : -z ≤ z)]
  change ((limit : Measure ℝ) {-z, z}).toNNReal = 0
  rw [((Set.countable_singleton z).insert (-z)).measure_zero (limit : Measure ℝ)]
  rfl

/-- Chapter 6 AIPW, one treatment arm. The fitted-minus-oracle score
splits into a product of nuisance errors and two conditionally centered
terms when p and m are the true arm probability and arm mean. This
identity holds observation by observation even for same-sample fits. -/
theorem aipwScoreExpansion (a y p q m f : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (f+a*(y-f)/q) - (m+a*(y-m)/p) =
      (q-p)*(f-m)/q + (p-a)*(f-m)/q + a*(y-m)*(1/q-1/p) := by
  field_simp [hp,hq]
  ring

/-- Under overlap, the root-n scaled population contribution vanishes
when the scaled product of uniform errors tends to zero. The remaining
two empirical terms in the score expansion require sampling control. -/
theorem aipwProductRate (bias errP errM : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (bound : ∀ n, |bias n| ≤ (errP n * errM n)/c)
    (rate : Tendsto (fun n : ℕ => Real.sqrt n * errP n * errM n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => Real.sqrt n * bias n) atTop (nhds 0) := by
  have small : Tendsto (fun n : ℕ => Real.sqrt n * errP n * errM n / c) atTop (nhds 0) := by
    simpa using rate.div_const c
  refine squeeze_zero_norm' ?_ small
  · filter_upwards with n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (bound n) (Real.sqrt_nonneg _)).trans_eq
      (by ring : Real.sqrt n * (errP n * errM n / c) = (Real.sqrt n * errP n * errM n) / c)

/-- Within one covariate profile, keep the two empirical fluctuations
explicit: the centered arm count and the arm outcome residual total.
The fitted probabilities and means may use the very same observations. -/
theorem aipwProfileExpansion {I : Type*} [Fintype I] (a y : I → ℝ)
    (p q m f : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) :
    (∑ i, ((f+a i*(y i-f)/q) - (m+a i*(y i-m)/p))) =
      (Fintype.card I : ℝ)*((q-p)*(f-m)/q) +
      ((∑ i : I, (p - a i))*((f-m)/q)) +
      (∑ i, a i*(y i-m))*(1/q-1/p) := by
  simp_rw [aipwScoreExpansion _ _ _ _ _ _ hp hq, mul_div_assoc (p-_) (f-m)]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.sum_mul]

/-- The root-n profile fluctuation and its fitted multiplier may be
dependent. Tight fluctuations times errors vanishing in probability
vanish in probability, expressed directly in tail probabilities. -/
theorem sameSampleProduct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (score err : ℕ → Ω → ℝ)
    (tight : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, μ.real {ω | M < |score n ω|} < δ)
    (consistent : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∀ᶠ n in atTop, μ.real {ω | ε < |err n ω|} < δ)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, μ.real {ω | ε < |score n ω * err n ω|} < δ := by
  obtain ⟨M, hm, ht⟩ := tight (δ/2) (half_pos hd)
  filter_upwards [ht, consistent (ε/M) (δ/2) (div_pos he hm) (half_pos hd)] with n hs hr
  have sub : {ω | ε < |score n ω * err n ω|} ⊆
      {ω | M < |score n ω|} ∪ {ω | ε/M < |err n ω|} := by
    intro ω h
    change M < |score n ω| ∨ ε/M < |err n ω|
    by_contra! small
    have b := mul_le_mul small.1 small.2 (abs_nonneg _) hm.le
    rw [mul_div_cancel₀ _ hm.ne'] at b
    exact (not_lt_of_ge b) (by simpa [abs_mul] using h)
  have bound := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
  linarith

open ProbabilityTheory

/-- Uniform root-n fluctuation bound for a profile count or residual sum.
Use each subject's profile-marked contribution as X, including zeros
from outside the profile. No minimum realized cell size is needed. -/
theorem profileFluctuationTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (mom : ∀ i, MemLp (X i) 2 μ) (ind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (V M : ℝ) (bound : ∀ i, variance (X i) μ ≤ V) (hm : 0 < M) :
    let total := ∑ i, X i
    μ {ω | M * Real.sqrt n ≤ |total ω - ∫ u, total u ∂μ|} ≤ ENNReal.ofReal (V/M^2) := by
  intro total
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have threshold := mul_pos hm (Real.sqrt_pos.2 hn')
  have tail := meas_ge_le_variance_div_sq (μ := μ)
    (memLp_finset_sum' Finset.univ (fun i _ => mom i)) threshold
  apply tail.trans
  apply ENNReal.ofReal_le_ofReal
  rw [IndepFun.variance_sum (fun i _ => mom i) (fun _ _ _ _ hij => ind hij)]
  have sumBound : (∑ i, variance (X i) μ) ≤ n*V := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => bound i)
  rw [mul_pow, Real.sq_sqrt hn'.le]
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hm) hn') (sq_pos_of_pos hm)).2
  nlinarith [mul_le_mul_of_nonneg_right sumBound (sq_nonneg M)]

/-- Probability that any cell count falls below n*c when each expected
count is at least 2*n*c. Independence is across subjects within each cell. -/
theorem profileCountFloorTail {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (X : I → Fin n → Ω → ℝ) (c V : ℝ) (hc : 0 < c)
    (mom : ∀ i j, MemLp (X i j) 2 μ)
    (ind : ∀ i, Pairwise (fun a b => IndepFun (X i a) (X i b) μ))
    (varBound : ∀ i j, variance (X i j) μ ≤ V)
    (meanBound : ∀ i, 2*(n:ℝ)*c ≤ ∫ ω, (∑ j, X i j) ω ∂μ) :
    μ {ω | ∃ i, (∑ j, X i j) ω < n*c} ≤
      Fintype.card I • ENNReal.ofReal (V/(c^2*n)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let bad := fun i => {ω | (∑ j, X i j) ω < n*c}
  have one (i) : μ (bad i) ≤ ENNReal.ofReal (V/(c^2*n)) := by
    have tail := profileFluctuationTail μ hn (X i) (mom i) (ind i) V
      (c*Real.sqrt n) (varBound i) (mul_pos hc (Real.sqrt_pos.2 hn'))
    rw [mul_pow, Real.sq_sqrt hn'.le] at tail
    apply le_trans (measure_mono ?_) tail
    intro ω h
    change (∑ j, X i j) ω < n*c at h
    change c * Real.sqrt n * Real.sqrt n ≤ |(∑ j, X i j) ω - _|
    rw [mul_assoc, Real.mul_self_sqrt hn'.le]
    exact le_trans (by linarith [meanBound i]) (neg_le_abs _)
  change μ {ω | ∃ i, ω ∈ bad i} ≤ _
  rw [show {ω | ∃ i, ω ∈ bad i} = ⋃ i, bad i by ext; simp]
  exact (measure_iUnion_fintype_le μ bad).trans
    (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => one i))

/-- For a fixed finite set of profiles, transfer the component tail bounds
to the scaled prediction loss. Apply with loss = n times squared prediction
loss and r = sqrt(n) times each profile's empirical residual share. -/
theorem profilePredictionTail {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (good : Set Ω)
    (loss : Ω → ℝ) (r mass : I → Ω → ℝ) (c M : ℝ) (hc : 0 < c) (hm : 0 ≤ M)
    (floor : ∀ ω ∈ good, ∀ i, c ≤ mass i ω)
    (fit : ∀ ω ∈ good, loss ω ≤ ∑ i, (r i ω)^2 / mass i ω) :
    μ.real {ω | (Fintype.card I : ℝ)*(M^2/c) < loss ω} ≤
      μ.real goodᶜ + ∑ i, μ.real {ω | M < |r i ω|} := by
  classical
  let tail := fun i => {ω | M < |r i ω|}
  have sub : {ω | (Fintype.card I : ℝ)*(M^2/c) < loss ω} ⊆ goodᶜ ∪ ⋃ i, tail i := by
    intro ω h
    by_contra outside
    rw [Set.mem_union, not_or] at outside
    have g : ω ∈ good := by simpa using outside.1
    have small (i : I) : |r i ω| ≤ M := by
      apply le_of_not_gt
      exact fun hi => outside.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have part (i : I) : (r i ω)^2 / mass i ω ≤ M^2/c := by
      apply div_le_div₀ (sq_nonneg M) _ hc (floor ω g i)
      simpa using pow_le_pow_left₀ (abs_nonneg _) (small i) 2
    have b := (fit ω g).trans (Finset.sum_le_sum (fun i _ => part i))
    exact (not_lt_of_ge (by simpa [nsmul_eq_mul] using b)) h
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_iUnion_fintype_le tail) _))

/-- Summing negligible same-sample remainders across a fixed set of profiles
preserves convergence in probability. Profiles may be dependent. -/
theorem profileRemainderSum {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : ι → ℕ → Ω → ℝ) (s : Finset ι)
    (small : ∀ i ∈ s, ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∀ᶠ n in atTop, μ.real {ω | ε < |r i n ω|} < δ)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ n in atTop, μ.real {ω | ε < |∑ i ∈ s, r i n ω|} < δ := by
  classical
  induction s using Finset.induction_on generalizing ε δ with
  | empty => exact Filter.Eventually.of_forall (fun n => by simp [he.not_lt, hd])
  | @insert i t hi ih =>
    have a := small i (Finset.mem_insert_self _ _) (ε/2) (δ/2) (half_pos he) (half_pos hd)
    have b := ih (fun j hj => small j (Finset.mem_insert_of_mem hj))
      (ε/2) (δ/2) (half_pos he) (half_pos hd)
    filter_upwards [a, b] with n ha hb
    have sub : {ω | ε < |∑ j ∈ insert i t, r j n ω|} ⊆
        {ω | ε/2 < |r i n ω|} ∪ {ω | ε/2 < |∑ j ∈ t, r j n ω|} := by
      intro ω h
      simp only [Set.mem_setOf_eq, Finset.sum_insert hi] at h
      change ε/2 < |r i n ω| ∨ ε/2 < |∑ j ∈ t, r j n ω|
      by_contra! bounds
      obtain ⟨h₁, h₂⟩ := bounds
      linarith [abs_add_le (r i n ω) (∑ j ∈ t, r j n ω) ]
    have u := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
    linarith

/-- Across finitely many profiles, the AIPW product remainder is negligible
if one nuisance error is root-n tight, the other is consistent, and the
empirical share divided by fitted arm probability is uniformly bounded. -/
theorem aipwProfileProductLimit {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p m w : I → ℕ → Ω → ℝ)
    (C : ℝ) (hc : 0 < C) (bound : ∀ i n ω, |w i n ω| ≤ C)
    (rate : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ (n : ℕ) in atTop, μ.real {ω | M < |Real.sqrt n * p i n ω|} < δ)
    (consistent : ∀ i, ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∀ᶠ (n : ℕ) in atTop, μ.real {ω | ε < |m i n ω|} < δ)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ (n : ℕ) in atTop, μ.real {ω | ε < |Real.sqrt n * ∑ i, w i n ω * p i n ω * m i n ω|} < δ := by
  let r := fun i (n : ℕ) ω => Real.sqrt n * (w i n ω * p i n ω * m i n ω)
  have small (i) (e d : ℝ) (h : 0 < e) (h' : 0 < d) :
      ∀ᶠ (n : ℕ) in atTop, μ.real {ω | e < |r i n ω|} < d := by
    filter_upwards [sameSampleProduct μ (fun n ω => Real.sqrt n * p i n ω)
      (m i) (rate i) (consistent i) (e/C) d (div_pos h hc) h'] with n hn
    apply lt_of_le_of_lt (measureReal_mono ?_) hn
    intro ω hω
    change e/C < |Real.sqrt n * p i n ω * m i n ω|
    apply (div_lt_iff₀ hc).2
    have eq : r i n ω = (Real.sqrt n * p i n ω * m i n ω)*w i n ω := by dsimp [r]; ring
    change e < |r i n ω| at hω
    rw [eq, abs_mul] at hω
    exact hω.trans_le (mul_le_mul_of_nonneg_left (bound i n ω) (abs_nonneg _))
  simpa only [Finset.mul_sum, r] using profileRemainderSum μ r Finset.univ
    (fun i _ => small i) ε δ he hd

/-- Conditional second moment of the centered oracle AIPW contrast in a
profile with finite conditional outcome laws. h is the profile contrast
minus the population ATE. Residuals are centered within treatment arm. -/
theorem oracleProfileSecondMoment {I : Type*} [Fintype I]
    (p h : ℝ) (hp : 0 < p) (hq : p < 1) (w₁ w₀ e₁ e₀ : I → ℝ)
    (one₁ : ∑ i, w₁ i = 1) (one₀ : ∑ i, w₀ i = 1)
    (zero₁ : ∑ i, w₁ i*e₁ i = 0) (zero₀ : ∑ i, w₀ i*e₀ i = 0) :
    p*(∑ i, w₁ i*(h + e₁ i/p)^2) +
      (1-p)*(∑ i, w₀ i*(h - e₀ i/(1-p))^2) =
    h^2 + (∑ i, w₁ i*e₁ i^2)/p + (∑ i, w₀ i*e₀ i^2)/(1-p) := by
  have expand (w e : I → ℝ) (a : ℝ) (mass : ∑ i, w i = 1)
      (center : ∑ i, w i*e i = 0) :
      (∑ i, w i*(h + a*e i)^2) = h^2 + a^2*∑ i, w i*e i^2 := by
    simp_rw [show ∀ i, w i*(h+a*e i)^2 =
      h^2*w i + (2*h*a)*(w i*e i) + a^2*(w i*e i^2) from fun i => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, mass, center]
    ring
  simp_rw [div_eq_inv_mul, sub_eq_add_neg (a := h), ← neg_mul]
  rw [expand _ _ _ one₁ zero₁, expand _ _ _ one₀ zero₀]
  field_simp [hp.ne', (sub_pos.mpr hq).ne']
  ring

/-- Strong consistency of the oracle sample variance in its raw-moment
form, including the Bessel correction used by R. -/
theorem oracleSampleVarianceLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (mom : MemLp (X 0) 2 μ)
    (ind : Pairwise (fun i j => IndepFun (X i) (X j) μ))
    (ident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ =>
      ((∑ i ∈ Finset.range n, (X i ω)^2)/(n:ℝ) -
      ((∑ i ∈ Finset.range n, X i ω)/(n:ℝ))^2) / (1 - 1/(n:ℝ)))
      atTop (nhds (variance (X 0) μ)) := by
  have sqMeas : Measurable (fun x : ℝ => x^2) := measurable_id.pow_const 2
  have mean := strong_law_ae_real X (mom.integrable (by norm_num)) ind ident
  have second := strong_law_ae_real (fun i ω => (X i ω)^2) mom.integrable_sq
    (fun i j hij => (ind hij).comp sqMeas sqMeas) (fun i => (ident i).comp sqMeas)
  have corr : Tendsto (fun n : ℕ => 1 - 1/(n:ℝ)) atTop (nhds (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [mean, second] with ω h₁ h₂
  simpa [variance_def' mom] using (h₂.sub (h₁.pow 2)).div corr one_ne_zero

/-- Transfer relative standard-error consistency from oracle to fitted
scores. Both SDs use sample means and the n-1 divisor. -/
theorem fittedScaleRatioTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 < n) (x y : Ω → Fin n → ℝ)
    (mx my : Ω → ℝ) (hx : ∀ ω, ∑ i, x ω i = n * mx ω)
    (hy : ∀ ω, ∑ i, y ω i = n * my ω) (σ ε : ℝ) (hσ : 0 < σ) :
    let sd := fun (v : Ω → Fin n → ℝ) (m : Ω → ℝ) ω =>
      Real.sqrt (∑ i, (v ω i-m ω)^2) / Real.sqrt (n-1 : ℝ)
    let err := fun ω => Real.sqrt (∑ i, (x ω i-y ω i)^2) / Real.sqrt (n-1 : ℝ)
    μ.real {ω | ε < |sd x mx ω / σ - 1|} ≤
      μ.real {ω | σ*ε/2 < err ω} + μ.real {ω | ε/2 < |sd y my ω / σ - 1|} := by
  intro sd err
  apply le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro ω h
  change σ*ε/2 < err ω ∨ ε/2 < |sd y my ω / σ - 1|
  by_contra! small
  have bound := SmokingCessation.fittedScoreSDBound hn (x ω) (y ω) (mx ω) (my ω) (hx ω) (hy ω)
  change |sd x mx ω - sd y my ω| ≤ err ω at bound
  have half : |(sd x mx ω - sd y my ω)/σ| ≤ ε/2 := by
    rw [abs_div, abs_of_pos hσ, div_le_iff₀ hσ]
    linarith [small.1]
  have eq : sd x mx ω / σ - 1 =
      (sd x mx ω - sd y my ω)/σ + (sd y my ω/σ - 1) := by ring
  change ε < |sd x mx ω / σ - 1| at h
  rw [eq] at h
  linarith [abs_add_le ((sd x mx ω - sd y my ω)/σ) (sd y my ω/σ - 1), small.2]

/-- Sample-variance perturbation for the AIPW standard error. Use centered
oracle scores x, centered fitted-minus-oracle scores e, and d = n - 1. -/
theorem scoreVariancePerturbation {ι : Type*} [Fintype ι] (x e : ι → ℝ)
    (d : ℝ) (hd : 0 < d) :
    let moment := fun (v : ι → ℝ) => (∑ i, v i ^ 2) / d
    (moment (fun i => x i + e i) - moment x - moment e)^2 ≤
      4 * moment x * moment e := by
  intro moment
  have expand : (∑ i, (x i + e i)^2) =
      (∑ i, x i^2) + (∑ i, e i^2) + 2 * ∑ i, x i * e i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  dsimp [moment]
  rw [expand]
  field_simp [hd.ne']
  rw [← sq d]
  apply div_le_div_of_nonneg_right _ (sq_nonneg d)
  nlinarith [Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x e]

/-- Bound the squared error of one arm score using the errors in its
outcome prediction and inverse weight. The weight includes the arm indicator. -/
theorem armScoreSquaredError (y m f w v A B D : ℝ)
    (hw : |1 - w| ≤ A) (hout : |f - m| ≤ B) (hinv : |w - v| ≤ D) :
    ((f + w*(y-f)) - (m + v*(y-m)))^2 ≤
      2*(A*B)^2 + 2*D^2*(y-m)^2 := by
  have h := mul_le_mul hw hout (abs_nonneg _) ((abs_nonneg _).trans hw)
  rw [← abs_mul] at h
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hd := pow_le_pow_left₀ (abs_nonneg _) hinv 2
  rw [sq_abs] at hs hd
  have hres := mul_le_mul_of_nonneg_right hd (sq_nonneg (y-m))
  have split : (f + w*(y-f)) - (m + v*(y-m)) =
      (1-w)*(f-m) + (w-v)*(y-m) := by ring
  rw [split]
  nlinarith [sq_nonneg ((1-w)*(f-m) - (w-v)*(y-m))]

/-- Four equally likely binary covariate profiles, ordered 00, 01, 10, 11.
Both potential outcomes equal the discordance indicator. All main-effect
population score equations hold for the stated fits despite a biased ATE. -/
theorem mainEffectsMisspecification :
    let p : Fin 4 → ℝ := ![1/4, 3/4, 3/4, 1/4]
    let y : Fin 4 → ℝ := ![0, 1, 1, 0]
    let features : Fin 3 → Fin 4 → ℝ := ![![1,1,1,1], ![0,0,1,1], ![0,1,0,1]]
    (∀ j, (∑ i, features j i * (p i - 1/2)) = 0 ∧
      (∑ i, features j i * p i * (y i - 3/4)) = 0 ∧
      (∑ i, features j i * (1-p i) * (y i - 1/4)) = 0) ∧
    (∑ i, (1/4 : ℝ) * (3/4 - 1/4 + p i / (1/2) * (y i - 3/4)
      - (1-p i) / (1/2) * (y i - 1/4))) = 1/2 ∧
    (∑ i, (1/4 : ℝ) * (y i - y i)) = 0 := by
  dsimp only
  constructor
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  · norm_num [Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

end CausalEconometrics.RegressionAdjustment
namespace CausalEconometrics.RegressionAdjustment
/-- After deleting one control, its OLS coefficient adjustment solves the
reduced normal equations. The old Gram system sends v to the deleted row. -/
theorem controlDeletionNormal {K : Type*} [Fintype K] (G : K → K → ℝ)
    (x v : K → ℝ) (residual : ℝ) (solve : ∀ k, ∑ j, G k j*v j = x k)
    (regular : (∑ j, x j*v j) ≠ 1) (k : K) :
    let h := ∑ j, x j*v j
    ∑ j, (G k j-x k*x j)*(-residual/(1-h)*v j) = -residual*x k := by
  intro h
  have nz : 1-h ≠ 0 := sub_ne_zero.mpr (Ne.symm regular)
  simp_rw [show ∀ j, (G k j-x k*x j)*(-residual/(1-h)*v j) =
    (-residual/(1-h))*(G k j*v j-x k*(x j*v j)) by intro j; ring]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, solve]
  change -residual/(1-h)*(x k-x k*h) = _
  field_simp [nz]
  <;> ring
end CausalEconometrics.RegressionAdjustment
namespace CausalEconometrics.RegressionAdjustment
/-- After centering treatment within strata, the common slope is a
variance-weighted average of the stratum contrasts. -/
theorem commonSlopeStrata {I : Type*} [Fintype I]
    (mass p m1 m0 intercept : I → ℝ) (b : ℝ)
    (normal : ∑ i, mass i*(p i*(1-p i)*(m1 i-intercept i-b) +
        (1-p i)*(-p i)*(m0 i-intercept i)) = 0)
    (overlap : ∑ i, mass i*p i*(1-p i) ≠ 0) :
    b = (∑ i, mass i*p i*(1-p i)*(m1 i-m0 i)) /
        (∑ i, mass i*p i*(1-p i)) := by
  apply (eq_div_iff overlap).mpr
  have each (i : I) : mass i*(p i*(1-p i)*(m1 i-intercept i-b) +
      (1-p i)*(-p i)*(m0 i-intercept i)) =
      mass i*p i*(1-p i)*(m1 i-m0 i) - b*(mass i*p i*(1-p i)) := by ring
  simp_rw [each, Finset.sum_sub_distrib, ← Finset.mul_sum] at normal
  linarith
end CausalEconometrics.RegressionAdjustment
namespace CausalEconometrics.RegressionAdjustment
/-- Partialling out the additive features expresses the common slope as a
signed weighted mean of the interacted fit's individual contrasts. -/
theorem residualWeightedContrast {I : Type*} [Fintype I]
    (r a base gain err : I → ℝ) (b : ℝ)
    (baseline : ∑ i, r i*base i = 0) (orth : ∑ i, r i*err i = 0)
    (normal : ∑ i, r i*(base i + a i*gain i + err i - b*a i) = 0)
    (ident : ∑ i, r i*a i ≠ 0) :
    b = (∑ i, r i*a i*gain i)/(∑ i, r i*a i) := by
  apply (eq_div_iff ident).mpr
  have split (i : I) : r i*(base i+a i*gain i+err i-b*a i) =
      r i*base i+r i*a i*gain i+r i*err i-b*(r i*a i) := by ring
  simp_rw [split, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, baseline, orth] at normal
  linarith
end CausalEconometrics.RegressionAdjustment
namespace CausalEconometrics.RegressionAdjustment
/-- For an arm encoded by sign -1 (treated) or +1 (control), differentiate
its inverse logistic probability times its outcome residual. -/
theorem ipwraResidualSlope (η m : ℝ → ℝ) (t sign y dη dm : ℝ)
    (hp : HasDerivAt η dη t) (hm : HasDerivAt m dm t) :
    HasDerivAt (fun s => (1+Real.exp (sign*η s))*(y-m s))
      (Real.exp (sign*η t)*sign*dη*(y-m t) - (1+Real.exp (sign*η t))*dm) t := by
  convert (((hp.const_mul sign).exp.const_add 1).mul (hm.const_sub y)) using 1 <;> ring
end CausalEconometrics.RegressionAdjustment
namespace CausalEconometrics.RegressionAdjustment
/-- Changing an arm's linear outcome regression in an augmented mean
pairs the coefficient changes with the inverse-weight covariate imbalances. -/
theorem augmentedFitDifference {I K : Type*} [Fintype I] [Fintype K]
    (x : I → K → ℝ) (w y old : I → ℝ) (change : K → ℝ) :
    let newFit := fun i => old i + ∑ k, x i k*change k
    (∑ i, (newFit i+w i*(y i-newFit i))) -
      (∑ i, (old i+w i*(y i-old i))) =
      ∑ k, (∑ i, (1-w i)*x i k)*change k := by
  intro newFit
  rw [← Finset.sum_sub_distrib]
  have each (i : I) : newFit i+w i*(y i-newFit i)-(old i+w i*(y i-old i)) =
      (1-w i)*(∑ k, x i k*change k) := by dsimp [newFit]; ring
  simp_rw [each, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
/-- Equation 10 divides the weighted control total by the treated count.
A common outcome shift cancels precisely when the weight totals balance. -/
theorem attOutcomeShift {I : Type*} [Fintype I] (treated odds y : I → ℝ)
    (shift : ℝ) (positive : 0 < ∑ i, treated i) :
    let estimate := fun f : I → ℝ =>
      (∑ i, (treated i - odds i)*f i) / (∑ i, treated i)
    estimate (fun i => y i + shift) - estimate y =
      shift * (1 - (∑ i, odds i)/(∑ i, treated i)) := by
  intro estimate
  dsimp [estimate]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  field_simp [positive.ne']
  ring

/-- Deleting one control changes the normalized ATT through its own outcome
and through the refitted normalized weights on the remaining controls. -/
theorem attControlRefit {I : Type*} [Fintype I] (old new y : I → ℝ)
    (p deleted treated : ℝ) (oldUnit : ∑ i, old i = 1) (newUnit : ∑ i, new i = 1) :
    let keep := ∑ i, old i * y i
    (treated - ∑ i, new i * y i) - (treated - (p*deleted + (1-p)*keep)) =
      p*(deleted-keep) - ∑ i, (new i-old i)*(y i-keep) := by
  intro keep
  simp_rw [mul_sub,sub_mul]
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,oldUnit,newUnit]
  dsimp [keep]
  ring

end CausalEconometrics.RegressionAdjustment
