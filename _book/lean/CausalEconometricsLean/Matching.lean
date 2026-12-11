import CausalEconometricsLean.RegressionAdjustment

namespace CausalEconometrics.Matching

/-- One match per treated unit. Collecting the row-wise contrasts by donor
makes a reused control's weight its multiplicity divided by the treated count. -/
theorem reuseContrast {T C : Type*} [Fintype T] [Fintype C] [DecidableEq C]
    (donor : T → C) (yt : T → ℝ) (yc : C → ℝ) :
    (∑ i, (yt i - yc (donor i))) / Fintype.card T =
    (∑ i, yt i) / Fintype.card T -
    (∑ j, (∑ i : T, if donor i = j then (1:ℝ) else 0) * yc j) / Fintype.card T := by
  have h : (∑ j, (∑ i : T, if donor i = j then (1:ℝ) else 0) * yc j) =
      ∑ i, yc (donor i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  rw [h, Finset.sum_sub_distrib, sub_div]

/-- Relative to independent matched rows of equal variance, reuse adds
two variance contributions per unordered pair sharing a donor. -/
theorem donorPairVariance {C : Type*} [Fintype C] (k : C → ℕ) (n variance : ℝ)
    (count : ∑ j, (k j : ℝ) = n) (hn : 0 < n) :
    variance * (∑ j, ((k j : ℝ)/n)^2) =
      variance/n + 2*variance*(∑ j, ((k j).choose 2 : ℝ))/n^2 := by
  have pair (m : ℕ) : (m : ℝ)^2 = m + 2*(m.choose 2 : ℝ) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Nat.choose_succ_succ]
      push_cast
      simp only [Nat.choose_one_right]
      nlinarith
  simp_rw [div_pow, ← Finset.sum_div, pair, Finset.sum_add_distrib, ← Finset.mul_sum, count]
  field_simp
  ring

/-- Unequal donor weights reduce effective sample size below the number
of donors. The inequality is Cauchy–Schwarz applied to the weight vector. -/
theorem essBound {C : Type*} [Fintype C] (w : C → ℝ)
    (positive : 0 < ∑ i, (w i)^2) :
    (∑ i, w i)^2 / (∑ i, (w i)^2) ≤ Fintype.card C := by
  apply (div_le_iff₀ positive).2
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : C => (1:ℝ)) w
  simpa using h

open MeasureTheory ProbabilityTheory

/-- With the match held fixed, independent donor outcomes of common
variance v have weighted-mean variance v divided by donor ESS. -/
theorem donorMeanVariance {Ω C : Type*} [MeasurableSpace Ω] [Fintype C]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w : C → ℝ) (y : C → Ω → ℝ)
    (mom : ∀ i, MemLp (y i) 2 μ)
    (ind : Pairwise (fun i j => IndepFun (y i) (y j) μ))
    (v : ℝ) (common : ∀ i, variance (y i) μ = v)
    (total : (∑ i, w i) ≠ 0) (squares : (∑ i, (w i)^2) ≠ 0) :
    variance ((∑ i, w i)⁻¹ • (∑ i, w i • y i)) μ =
      v / ((∑ i, w i)^2 / ∑ i, (w i)^2) := by
  have pair : Pairwise (fun i j => IndepFun (w i • y i) (w j • y j) μ) := by
    intro i j hij
    exact (ind hij).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  rw [variance_smul, IndepFun.variance_sum (fun i _ => (mom i).const_smul (w i))
    (fun _ _ _ _ hij => pair hij)]
  simp_rw [variance_smul, common, ← Finset.sum_mul]
  field_simp [total, squares]
  <;> ring

/-- Difference in conditional variances for two fixed linear contrasts.
Use equal coefficients for treated units and negative normalized control
weights for an ATT comparison. Donor variances may differ. -/
theorem contrastVarianceDifference {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (w v : I → ℝ) (Y : I → Ω → ℝ)
    (mom : ∀ i, MemLp (Y i) 2 μ) (ind : Pairwise (fun i j => IndepFun (Y i) (Y j) μ)) :
    variance (∑ i, w i • Y i) μ - variance (∑ i, v i • Y i) μ =
      ∑ i, (w i^2 - v i^2) * variance (Y i) μ := by
  have formula (a : I → ℝ) : variance (∑ i, a i • Y i) μ =
      ∑ i, a i^2 * variance (Y i) μ := by
    have pair : Pairwise (fun i j => IndepFun (a i • Y i) (a j • Y j) μ) := by
      intro i j hij
      exact (ind hij).comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
    rw [IndepFun.variance_sum (fun i _ => (mom i).const_smul (a i)) (fun _ _ _ _ h => pair h)]
    simp_rw [variance_smul]
  rw [formula w, formula v, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm

/-- For a scalar contrast with the same bread matrix in both sandwich
estimators, let s be the projected score contribution of each observation.
The uncorrected clustered meat differs from the individual meat by the
sum of all ordered within-subclass cross products. -/
theorem subclassVarianceDifference {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (s : G → I → ℝ) :
    (∑ g, (∑ i, s g i)^2) - (∑ g, ∑ i, (s g i)^2) =
      ∑ g, ∑ i, ∑ j ∈ Finset.univ.erase i, s g i*s g j := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  rw [sq,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),sq]
  ring

/-- Two subclasses of size two, with zero total score and the same
individual meat. The paired scores can increase or decrease the meat. -/
theorem subclassVarianceEitherDirection :
    let individual : ℝ := 1^2+1^2+(-1)^2+(-1)^2
    (1+1)^2+(-1-1)^2 > individual ∧ (1-1)^2+(1-1)^2 < individual := by
  norm_num

/-- Exact change of target when matching discards treated observations.
Both subgroups are nonempty. Effects are unit-level potential-outcome
contrasts, irrespective of whether they are observed. -/
theorem discardedTreatedGap {K D : Type*} [Fintype K] [Fintype D] [Nonempty K] [Nonempty D]
    (kept : K → ℝ) (dropped : D → ℝ) :
    let k : ℝ := Fintype.card K
    let d : ℝ := Fintype.card D
    ((∑ i, kept i) + ∑ j, dropped j)/(k+d) - (∑ i, kept i)/k =
      d/(k+d) * ((∑ j, dropped j)/d - (∑ i, kept i)/k) := by
  dsimp only
  have hk : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  field_simp [hk.ne', hd.ne', (add_pos hk hd).ne']
  <;> ring

/-- If only the discarded group's mean effect is unknown, its feasible
interval maps exactly to the following interval for the full treated mean. -/
theorem discardedEffectRange (share kept lo hi effect : ℝ) (hs : 0 < share) :
    (∃ missing ∈ Set.Icc lo hi, effect = kept + share*(missing-kept)) ↔
      effect ∈ Set.Icc (kept+share*(lo-kept)) (kept+share*(hi-kept)) := by
  constructor
  · rintro ⟨m,⟨hl,hu⟩,rfl⟩
    constructor <;> nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hl),
      mul_nonneg hs.le (sub_nonneg.mpr hu)]
  · rintro ⟨hl,hu⟩
    refine ⟨kept + (effect-kept)/share, ⟨?_,?_⟩, ?_⟩
    · have h : lo-kept ≤ (effect-kept)/share := (le_div_iff₀ hs).mpr (by linarith)
      linarith
    · have h : (effect-kept)/share ≤ hi-kept := (div_le_iff₀ hs).mpr (by linarith)
      linarith
    · field_simp
      <;> ring

/-- ATT full matching assigns each control in subclass s the ratio of
treated to control counts, up to a common positive normalization. For
arbitrary subclass means, the weighted contrast is the treated-share
average of the within-subclass contrasts. -/
theorem fullMatchContrast {S : Type*} [Fintype S]
    (nt nc tmean cmean : S → ℝ) (scale : ℝ)
    (controls : ∀ s, 0 < nc s) (positive : 0 < ∑ s, nt s) (hs : 0 < scale) :
    let w := fun s => scale * nt s / nc s
    (∑ s, nt s * tmean s)/(∑ s, nt s) -
      (∑ s, nc s * w s * cmean s)/(∑ s, nc s * w s) =
      (∑ s, nt s * (tmean s-cmean s))/(∑ s, nt s) := by
  intro w
  have cancel s : nc s * w s = scale * nt s := by
    dsimp [w]
    field_simp [(controls s).ne']
  simp_rw [cancel, mul_assoc, mul_sub]
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
  field_simp [hs.ne', positive.ne']
  <;> ring

/-- Entropy balancing and just-identified ATT CBPS: with the same positive
base weights, two exponential tilts matching the same feature totals give
identical weights. Include the intercept to encode the normalization. -/
theorem exponentialBalanceUnique {I J : Type*} [Fintype I] [Fintype J]
    (base : I → ℝ) (feature : I → J → ℝ) (b c : J → ℝ) (positive : ∀ i, 0 < base i) :
    let eta := fun (coef : J → ℝ) i => ∑ j, coef j * feature i j
    let weight := fun coef i => base i * Real.exp (eta coef i)
    (∀ j, ∑ i, feature i j * weight b i = ∑ i, feature i j * weight c i) →
    ∀ i, weight b i = weight c i := by
  intro eta weight balance
  have eq := RegressionAdjustment.propensityScoreUnique base feature b c positive
    Real.exp Real.exp_strictMono
  have score (j) : ∑ i, feature i j *
      (base i * (Real.exp (eta b i) - Real.exp (eta c i))) = 0 := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (balance j)
  intro i
  exact congrArg (fun t => base i * Real.exp t) (eq score i)

/-- A feasible positive exponential tilt minimizes relative entropy over
all nonnegative weights satisfying the same balance constraints. -/
theorem entropyBalanceMinimum {I J : Type*} [Fintype I] [Fintype J]
    (base w v : I → ℝ) (x : I → J → ℝ) (b : J → ℝ)
    (hb : ∀ i, 0 < base i) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 ≤ v i)
    (tilt : ∀ i, Real.log (w i / base i) = ∑ j, b j * x i j)
    (mass : ∑ i, v i = ∑ i, w i)
    (balance : ∀ j, ∑ i, v i * x i j = ∑ i, w i * x i j) :
    ∑ i, w i * Real.log (w i / base i) ≤ ∑ i, v i * Real.log (v i / base i) := by
  have linear (u : I → ℝ) : (∑ i, u i * Real.log (w i / base i)) =
      ∑ j, b j * ∑ i, u i * x i j := by
    simp_rw [tilt, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have tangent (i) : v i * Real.log (w i / base i) + v i - w i ≤
      v i * Real.log (v i / base i) := by
    rcases (hv i).eq_or_lt with h | h
    · simp [← h, (hw i).le]
    have t := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (hw i) h)) h.le
    rw [Real.log_div (hw i).ne' h.ne', mul_sub, mul_sub, show v i * (w i / v i) = w i by field_simp] at t
    rw [Real.log_div (hw i).ne' (hb i).ne', Real.log_div h.ne' (hb i).ne']
    nlinarith
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => tangent i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mass, add_sub_cancel_right, linear] at h
  simpa only [linear w, balance] using h

/-- A common nonnegative set of normalized control weights can match the
treated feature vector only if every linear combination of its coordinates
lies within the corresponding donor bounds. -/
theorem balanceFeasibilityBound {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (x : I → J → ℝ) (target b : J → ℝ) (lo hi : ℝ)
    (positive : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (balance : ∀ j, ∑ i, w i * x i j = target j)
    (bounds : ∀ i, (∑ j, b j * x i j) ∈ Set.Icc lo hi) :
    (∑ j, b j * target j) ∈ Set.Icc lo hi := by
  have avg : (∑ i, w i * ∑ j, b j * x i j) = ∑ j, b j * target j := by
    simp_rw [← balance, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [← avg]
  constructor
  · calc lo = ∑ i, w i * lo := by rw [← Finset.sum_mul, mass, one_mul]
         _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bounds i).1 (positive i)
  · calc _ ≤ ∑ i, w i * hi := Finset.sum_le_sum fun i _ =>
           mul_le_mul_of_nonneg_left (bounds i).2 (positive i)
         _ = hi := by rw [← Finset.sum_mul, mass, one_mul]

private theorem affineMeanExpansion {I : Type*} [Fintype I] {J : Type*} [Fintype J] (a : ℝ) (b : J → ℝ) (w : I → ℝ) (f : I → J → ℝ) :
      (∑ i, w i * (a + ∑ j, b j * f i j)) =
        (∑ i, w i) * a + ∑ j, b j * ∑ i, w i * f i j := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Balance of feature means transfers to the untreated conditional mean
under an affine outcome model, even for disjoint treated and donor samples. -/
theorem balanceAffineOutcome {T C J : Type*} [Fintype T] [Fintype C] [Fintype J]
    (u : T → ℝ) (v : C → ℝ) (x : T → J → ℝ) (z : C → J → ℝ)
    (a : ℝ) (b : J → ℝ) (mass : ∑ i, u i = ∑ k, v k)
    (balance : ∀ j, ∑ i, u i * x i j = ∑ k, v k * z k j) :
    (∑ i, u i * (a + ∑ j, b j * x i j)) =
      ∑ k, v k * (a + ∑ j, b j * z k j) := by
  rw [affineMeanExpansion, affineMeanExpansion, mass]
  simp_rw [balance]

/-- Under a linear treatment log-odds model the population exponential
tilt of the control distribution recovers treated means for any outcome
regression, with the intercept cancelling upon normalization. -/
theorem oddsTiltTreatedMean {I : Type*} [Fintype I]
    (mass p score outcome : I → ℝ) (intercept : ℝ)
    (overlap : ∀ i, p i ∈ Set.Ioo 0 1)
    (logOdds : ∀ i, Real.log (p i / (1-p i)) = intercept + score i) :
    (∑ i, mass i*(1-p i)*Real.exp (score i)*outcome i) /
      (∑ i, mass i*(1-p i)*Real.exp (score i)) =
    (∑ i, mass i*p i*outcome i) / (∑ i, mass i*p i) := by
  have cell i : mass i*(1-p i)*Real.exp (score i) =
      Real.exp (-intercept)*(mass i*p i) := by
    have h := congrArg Real.exp (logOdds i)
    rw [Real.exp_log (div_pos (overlap i).1 (sub_pos.mpr (overlap i).2)),
      Real.exp_add, div_eq_iff (sub_pos.mpr (overlap i).2).ne'] at h
    rw [Real.exp_neg]
    field_simp
    linear_combination -mass i * h
  simp_rw [cell, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

open Filter Topology in
/-- Pathwise limit of the fitted, normalized entropy-weighted mean on a
finite set of profiles. Coefficient consistency is an explicit premise. -/
theorem fittedTiltMeanLimit {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (freq y : ℕ → I → ℝ) (coef : ℕ → J → ℝ)
    (f m : I → ℝ) (b : J → ℝ)
    (hf : ∀ i, Tendsto (fun n => freq n i) atTop (𝓝 (f i)))
    (hy : ∀ i, Tendsto (fun n => y n i) atTop (𝓝 (m i)))
    (hb : ∀ j, Tendsto (fun n => coef n j) atTop (𝓝 (b j))) :
    let w := fun (c : J → ℝ) i => Real.exp (∑ j, c j * x i j)
    (∑ i, f i * w b i) ≠ 0 →
    Tendsto (fun n => (∑ i, freq n i * w (coef n) i * y n i) /
      (∑ i, freq n i * w (coef n) i)) atTop
      (𝓝 ((∑ i, f i * w b i * m i) / (∑ i, f i * w b i))) := by
  intro w den
  have cell i : Tendsto (fun n => freq n i * w (coef n) i) atTop
      (𝓝 (f i * w b i)) := by
    apply (hf i).mul
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_finset_sum _ fun j _ => (hb j).mul_const (x i j))
  exact (tendsto_finset_sum _ fun i _ => (cell i).mul (hy i)).div
    (tendsto_finset_sum _ fun i _ => cell i) den

open Filter Topology in
/-- Consistency of the entropy-weighted mean under an exponential
treated/control density ratio. The balance equations identify the
weights even when fitted coefficients are not identifiable. -/
theorem balancedTiltConsistency {I J : Type*} [Fintype I] [Fintype J]
    (x : Matrix I J ℝ) (f m : I → ℝ) (b : J → ℝ)
    (control treated y : ℕ → I → ℝ) (coef : ℕ → J → ℝ)
    (positive : ∀ i, 0 < f i) :
    let eta := fun (c : J → ℝ) i => ∑ j, c j * x i j
    let target := fun i => f i * Real.exp (eta b i)
    (∃ B : ℝ, ∀ᶠ n in atTop, ∀ i, |eta (coef n) i| ≤ B) →
    (∀ i, Tendsto (fun n => control n i) atTop (𝓝 (f i))) →
    (∀ i, Tendsto (fun n => treated n i) atTop (𝓝 (target i))) →
    (∀ i, Tendsto (fun n => y n i) atTop (𝓝 (m i))) →
    (∀ j, Tendsto (fun n => ∑ i, x i j *
      (control n i * Real.exp (eta (coef n) i) - treated n i)) atTop (𝓝 0)) →
    (∑ i, target i) ≠ 0 →
    Tendsto (fun n => (∑ i, control n i * Real.exp (eta (coef n) i) * y n i) /
      (∑ i, control n i * Real.exp (eta (coef n) i))) atTop
      (𝓝 ((∑ i, target i * m i) / ∑ i, target i)) := by
  intro eta target bound hc ht hy balance den
  have odds := RegressionAdjustment.boundedPropensityConsistency f x b control treated coef
    positive Real.exp Real.continuous_exp Real.exp_strictMono bound hc ht balance
  exact (tendsto_finset_sum _ fun i _ => ((hc i).mul (odds i)).mul (hy i)).div
    (tendsto_finset_sum _ fun i _ => (hc i).mul (odds i)) den

/-- Subtracting the donor residual from each treated regression contrast gives
the unit-by-unit bias correction, including when a donor is reused. -/
theorem correctedMatchContrast {T C : Type*} [Fintype T]
    (donor : T → C) (yt mt : T → ℝ) (yc mc : C → ℝ) :
    (∑ i, (yt i - (yc (donor i) + (mt i - mc (donor i))))) / Fintype.card T =
    (∑ i, (yt i - mt i)) / Fintype.card T -
    (∑ i, (yc (donor i) - mc (donor i))) / Fintype.card T := by
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- For a given match, a bound on the untreated mean difference within
each pair bounds the bias from substituting donors for treated units. -/
theorem matchDiscrepancyBound {T C : Type*} [Fintype T] [Nonempty T]
    (donor : T → C) (treatedMean : T → ℝ) (controlMean : C → ℝ)
    (distance : T → C → ℝ) (L : ℝ)
    (smooth : ∀ i, |treatedMean i - controlMean (donor i)| ≤ L * distance i (donor i)) :
    |(∑ i : T, (treatedMean i - controlMean (donor i))) / Fintype.card T| ≤
      L * ((∑ i, distance i (donor i)) / Fintype.card T) := by
  have pos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  rw [abs_div, abs_of_pos pos, ← mul_div_assoc, Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ pos.le
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => smooth i)

open Set

/-- Exact nonnegative balance is possible precisely when every linear
upper bound on control feature profiles also bounds the target. -/
theorem exactBalanceSeparation {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (target : J → ℝ) :
    (∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = target) ↔
    ∀ (f : (J → ℝ) →L[ℝ] ℝ) (b : ℝ), (∀ i, f (x i) ≤ b) → f target ≤ b := by
  classical
  let M : (I → ℝ) →ₗ[ℝ] (J → ℝ) := ∑ i, (LinearMap.proj i).smulRight (x i)
  have eval (w : I → ℝ) : M w = ∑ i, w i • x i := by
    simp [M,LinearMap.sum_apply]
  have hull : M '' stdSimplex ℝ I = convexHull ℝ (range x) := by
    rw [← convexHull_basis_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
    congr 2
    funext i
    simp [Function.comp_def,eval]
  constructor
  · rintro ⟨w,positive,mass,rfl⟩ f b bound
    rw [map_sum]
    calc
      _ = ∑ i, w i * f (x i) := by simp
      _ ≤ ∑ i, w i*b := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (positive i)
      _ = b := by rw [← Finset.sum_mul,mass,one_mul]
  · intro bounds
    have member : target ∈ convexHull ℝ (range x) := by
      by_contra missing
      obtain ⟨f,b,onHull,above⟩ := geometric_hahn_banach_closed_point
        (convex_convexHull ℝ (range x)) (Set.finite_range x).isClosed_convexHull missing
      exact (not_lt_of_ge (bounds f b fun i =>
        (onHull _ (subset_convexHull ℝ _ (mem_range_self i))).le)) above
    rw [← hull] at member
    obtain ⟨w,hw,eq⟩ := member
    exact ⟨w,hw.1,hw.2,(eval w).symm.trans eq⟩

/-- Balancing a binary indicator fixes its total weight. Its control
count therefore bounds any common weight floor, with equality exactly
when every control carrying the indicator receives that floor. -/
theorem indicatorFloorCertificate {I : Type*} (group : Finset I) (w : I → ℝ)
    (floor share : ℝ) (nonempty : group.Nonempty) (lower : ∀ i ∈ group, floor ≤ w i)
    (balanced : ∑ i ∈ group, w i = share) :
    floor ≤ share / group.card ∧
      (floor = share / group.card ↔ ∀ i ∈ group, w i = floor) := by
  have pos : (0:ℝ) < group.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have surplus : (∑ i ∈ group, (w i-floor)) = share-floor*group.card := by
    rw [Finset.sum_sub_distrib,balanced,Finset.sum_const,nsmul_eq_mul,mul_comm]
  have nn (i) (hi : i ∈ group) : 0 ≤ w i-floor := sub_nonneg.mpr (lower i hi)
  refine ⟨(le_div_iff₀ pos).2 (by linarith [Finset.sum_nonneg nn]), ?_⟩
  rw [eq_div_iff pos.ne']
  constructor
  · intro eq i hi
    have zero : (∑ i ∈ group, (w i-floor)) = 0 := by linarith
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg nn).1 zero i hi)
  · intro all
    have zero := Finset.sum_eq_zero (fun i hi => sub_eq_zero.mpr (all i hi))
    linarith

/-- A feasible weight vector equal to the positive part of a linear
feature score minimizes squared weights over all nonnegative competitors
with the same feature totals. The intercept is included as a feature. -/
theorem minimumSquaredBalance {I J : Type*} [Fintype I] [Fintype J]
    (x : I → J → ℝ) (coef : J → ℝ) (w v : I → ℝ)
    (certificate : ∀ i, w i = max 0 (∑ j, coef j*x i j))
    (positive : ∀ i, 0 ≤ v i)
    (balance : ∀ j, (∑ i, v i*x i j) = ∑ i, w i*x i j) :
    (∑ i, (v i-w i)^2) ≤ (∑ i, (v i)^2) - ∑ i, (w i)^2 := by
  let score := fun i => ∑ j, coef j*x i j
  have orth : (∑ i, score i*(v i-w i)) = 0 := by
    simp only [score, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      _ = coef j * ((∑ i, v i*x i j) - ∑ i, w i*x i j) := by
        rw [← Finset.sum_sub_distrib,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [balance,sub_self,mul_zero]
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, ((v i-w i)^2 + 2*(score i*(v i-w i))) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,orth]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      have hi : w i = max 0 (score i) := certificate i
      rcases le_total 0 (score i) with h | h
      · rw [max_eq_right h] at hi
        rw [hi]; nlinarith
      · rw [max_eq_left h] at hi
        rw [hi]; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (positive i)]

/-- A donor strictly ahead by more than four times the largest score
perturbation stays the unique nearest donor, with the donor pool fixed. -/
theorem nearestDonorStable {C : Type*} (s s' : ℝ) (p p' : C → ℝ) (best : C) (ε : ℝ)
    (treated : |s'-s| ≤ ε) (controls : ∀ j, |p' j-p j| ≤ ε)
    (margin : ∀ j, j ≠ best → |s-p best|+4*ε < |s-p j|) :
    ∀ j, j ≠ best → |s'-p' best| < |s'-p' j| := by
  have shift (j : C) : |(s'-p' j)-(s-p j)| ≤ 2*ε := by
    rw [show (s'-p' j)-(s-p j) = (s'-s)-(p' j-p j) by ring]
    linarith [abs_sub (s'-s) (p' j-p j), controls j]
  intro j ne
  have bound (v : C) := abs_abs_sub_abs_le_abs_sub (s'-p' v) (s-p v)
  linarith [(abs_le.mp ((bound best).trans (shift best))).2,
    (abs_le.mp ((bound j).trans (shift j))).1,margin j ne]
/-- With the treated sample fixed, changing donor assignments changes the
matched ATT only through the outcomes of reassigned controls. -/
theorem rematchedATT {T C : Type*} [Fintype T] [DecidableEq C] (old new : T → C)
    (yt : T → ℝ) (yc : C → ℝ) :
    (∑ i, (yt i-yc (new i))) / Fintype.card T -
      (∑ i, (yt i-yc (old i))) / Fintype.card T =
    (∑ i ∈ Finset.univ.filter (fun i => old i ≠ new i),
      (yc (old i)-yc (new i))) / Fintype.card T := by
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases eq : old i = new i
  · simp [eq]
  · simp [eq]

end CausalEconometrics.Matching
