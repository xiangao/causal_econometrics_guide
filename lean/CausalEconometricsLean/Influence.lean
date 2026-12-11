import Mathlib

namespace CausalEconometrics.Influence

/-- Conditional drift with fixed outcome and propensity predictions. -/
theorem treatedDrift (p q m f : ℝ) (hq : q ≠ 0) :
    p*(m-f)/q + f - m = (p-q)/q*(m-f) := by
  field_simp
  ring

/-- In a covariate stratum, v is residual treatment and u is the structural
outcome residual. Perturb both true nuisance regressions by t times arbitrary
directions dl and dm. Under the three centering moments, all linear terms in
the conditional expected score vanish. -/
theorem plrScoreDrift {ι : Type*} [Fintype ι]
    (w v u : ι → ℝ) (θ dl dm t : ℝ)
    (mass : ∑ i, w i = 1) (hv : ∑ i, w i * v i = 0)
    (hu : ∑ i, w i * u i = 0) (huv : ∑ i, w i * (u i * v i) = 0) :
    (∑ i, w i * ((θ*v i + u i - t*dl - θ*(v i-t*dm))*(v i-t*dm))) =
      t^2 * dm * (dl-θ*dm) := by
  have expand (i : ι) : w i * ((θ*v i + u i - t*dl - θ*(v i-t*dm))*(v i-t*dm)) =
      w i*(u i*v i) + (θ*t*dm-t*dl)*(w i*v i) -
        (t*dm)*(w i*u i) + (t^2*dm*(dl-θ*dm))*w i := by ring
  simp_rw [expand]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    mass, hv, hu, huv, mul_zero, add_zero, sub_zero, zero_add, mul_one]

/-- The empirical residual-on-residual score identifies a unique slope if
the sample has positive residual treatment variation. -/
theorem empiricalPLR {ι : Type*} [Fintype ι] (v r : ι → ℝ) (θ : ℝ)
    (rank : (∑ i, v i^2) ≠ 0) :
    (∑ i, (r i-θ*v i)*v i) = 0 ↔ θ = (∑ i, r i*v i)/(∑ i, v i^2) := by
  simp_rw [sub_mul, mul_assoc, ← sq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero, eq_div_iff rank, eq_comm]

/-- Projecting onto a common least-squares control space gives the adjusted
OLS slope. The three orthogonality conditions follow from the normal equations:
the full residual is orthogonal to treatment and its projection, and residual
treatment is orthogonal to the control component of the residualized outcome. -/
theorem residualSlopeFWL {I : Type*} [Fintype I] (d y md my control : I → ℝ) (θ : ℝ)
    (rank : (∑ i, (d i-md i)^2) ≠ 0)
    (treatmentEq : ∑ i, (y i-θ*d i-control i)*d i = 0)
    (projectedEq : ∑ i, (y i-θ*d i-control i)*md i = 0)
    (controlEq : ∑ i, (control i-my i+θ*md i)*(d i-md i) = 0) :
    θ = (∑ i, (y i-my i)*(d i-md i))/(∑ i, (d i-md i)^2) := by
  apply (empiricalPLR (fun i => d i-md i) (fun i => y i-my i) θ rank).mp
  have expand (i : I) : ((y i-my i)-θ*(d i-md i))*(d i-md i) =
      (y i-θ*d i-control i)*d i - (y i-θ*d i-control i)*md i +
      (control i-my i+θ*md i)*(d i-md i) := by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, treatmentEq, projectedEq, controlEq]
  ring

open MeasureTheory

/-- Chapter 8 product-rate bound on a general covariate space. The two
functions are the propensity and outcome errors; q is the working propensity. -/
theorem populationDriftBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b q : Ω → ℝ) (ε : ℝ) (positive : 0 < ε) (overlap : ∀ᵐ x ∂μ, ε ≤ q x)
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (_hq : AEMeasurable q μ) :
    ‖∫ x, (a x * b x) / q x ∂μ‖ ≤ ε⁻¹ *
      ((∫ x, ‖a x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) *
       (∫ x, ‖b x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ))) := by
  have prodInt : Integrable (fun x => ‖a x‖ * ‖b x‖) μ :=
    ha.norm.integrable_mul hb.norm
  have bound := norm_integral_le_of_norm_le (prodInt.const_mul ε⁻¹)
    (f := fun x => a x * b x / q x) (by
      filter_upwards [overlap] with x hx
      rw [norm_div, norm_mul, Real.norm_eq_abs (q x), abs_of_pos (positive.trans_le hx),
        div_eq_mul_inv, mul_comm _ (q x)⁻¹]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ positive hx) (by positivity))
  rw [integral_const_mul] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr positive.le)
  apply integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
  · simpa using ha
  · simpa using hb

/-- The population partialling-out score with binary treatment. The arm
means may have an arbitrary covariate-specific contrast. -/
theorem heterogeneousPLR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p m1 m0 : Ω → ℝ) (θ : ℝ)
    (hv : Integrable (fun x => p x*(1-p x)) μ)
    (ht : Integrable (fun x => p x*(1-p x)*(m1 x-m0 x)) μ)
    (overlap : 0 < ∫ x, p x*(1-p x) ∂μ) :
    let outcome := fun x => p x*m1 x+(1-p x)*m0 x
    (∫ x, p x*(m1 x-outcome x-θ*(1-p x))*(1-p x) +
      (1-p x)*(m0 x-outcome x-θ*(-p x))*(-p x) ∂μ) = 0 ↔
    θ = (∫ x, p x*(1-p x)*(m1 x-m0 x) ∂μ)/(∫ x, p x*(1-p x) ∂μ) := by
  dsimp only
  have factor (x : Ω) :
      p x*(m1 x-(p x*m1 x+(1-p x)*m0 x)-θ*(1-p x))*(1-p x) +
      (1-p x)*(m0 x-(p x*m1 x+(1-p x)*m0 x)-θ*(-p x))*(-p x) =
      p x*(1-p x)*(m1 x-m0 x) - θ*(p x*(1-p x)) := by ring
  simp_rw [factor]
  rw [integral_sub ht (hv.const_mul θ), integral_const_mul, sub_eq_zero,
    eq_div_iff overlap.ne', eq_comm]

open ProbabilityTheory

/-- Under a held-fixed training fit, evaluate the nuisance error on n
pairwise independent validation observations. The centered sum divided
by sqrt(n) has deviation probability bounded by the per-observation
variance divided by the squared threshold. -/
theorem validationErrorTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (err : Fin n → Ω → ℝ)
    (mom : ∀ i, MemLp (err i) 2 μ)
    (ind : Pairwise (fun i j => IndepFun (err i) (err j) μ))
    (v : ℝ) (common : ∀ i, variance (err i) μ = v) (c : ℝ) (hc : 0 < c) :
    let scaled := (Real.sqrt (n : ℝ))⁻¹ • (∑ i, err i)
    μ {ω | c ≤ |scaled ω - ∫ t, scaled t ∂μ|} ≤ ENNReal.ofReal (v/c^2) := by
  intro scaled
  have sumLp := memLp_finset_sum' Finset.univ (fun i _ => mom i)
  have bound := meas_ge_le_variance_div_sq (sumLp.const_smul (Real.sqrt (n : ℝ))⁻¹) hc
  have varEq : variance scaled μ = v := by
    dsimp only [scaled]
    rw [variance_smul, IndepFun.variance_sum (fun i _ => mom i) (fun _ _ _ _ h => ind h)]
    simp only [common, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp [ne_of_gt (Nat.cast_pos.mpr hn : (0:ℝ) < n)]
  simpa only [← varEq] using bound

/-- The full-sample scaled error is a sum of fold-scaled errors with
weights sqrt(n_k/N). For two folds the union bound works even when each
training set is the other fold's validation set. -/
theorem twoFoldErrorTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y : Ω → ℝ) (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    μ {ω | c ≤ |a*x ω + b*y ω|} ≤
      μ {ω | c/2 ≤ |x ω|} + μ {ω | c/2 ≤ |y ω|} := by
  apply le_trans (measure_mono (t := {ω | c/2 ≤ |x ω|} ∪ {ω | c/2 ≤ |y ω|}) ?_)
    (measure_union_le _ _)
  intro ω h
  change c ≤ |a*x ω + b*y ω| at h
  change c/2 ≤ |x ω| ∨ c/2 ≤ |y ω|
  by_contra! small
  have triangle := abs_add_le (a*x ω) (b*y ω)
  rw [abs_mul,abs_mul] at triangle
  linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (x ω)),
    mul_le_mul_of_nonneg_right hb (abs_nonneg (y ω))]

/-- Conversion from fold means to the full-sample normalization, allowing
unequal fold sizes. -/
theorem twoFoldScaling (n m x y : ℝ) (hn : 0 < n) (hm : 0 < m) :
    Real.sqrt (n+m) * ((n*x+m*y)/(n+m)) =
      (Real.sqrt n / Real.sqrt (n+m))*(Real.sqrt n*x) +
      (Real.sqrt m / Real.sqrt (n+m))*(Real.sqrt m*y) := by
  field_simp [(add_pos hn hm).ne', (Real.sqrt_pos.mpr (add_pos hn hm)).ne']
  nlinarith only [Real.sq_sqrt hn.le, Real.sq_sqrt hm.le,
    Real.sq_sqrt (add_pos hn hm).le,
    congrArg (fun z => z*(n*x+m*y)) (Real.sq_sqrt (add_pos hn hm).le),
    congrArg (fun z => z*x*(n+m)) (Real.sq_sqrt hn.le),
    congrArg (fun z => z*y*(n+m)) (Real.sq_sqrt hm.le)]

/-- Transfer a distributional approximation for the oracle statistic to
the fitted statistic. The approximation error adds the probability of a
large remainder and the target CDF variation across the tolerance. -/
theorem fittedCDFBound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (oracle fitted : Ω → ℝ) (F : ℝ → ℝ)
    (t δ e variation : ℝ)
    (approxCDF : ∀ u, |μ.real {ω | oracle ω ≤ u} - F u| ≤ e)
    (up : F (t+δ) - F t ≤ variation) (down : F t - F (t-δ) ≤ variation) :
    |μ.real {ω | fitted ω ≤ t} - F t| ≤
      e + variation + μ.real {ω | δ < |fitted ω-oracle ω|} := by
  let bad := {ω | δ < |fitted ω-oracle ω|}
  have upper : {ω | fitted ω ≤ t} ⊆ {ω | oracle ω ≤ t+δ} ∪ bad := by
    intro ω h
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · have hh : |fitted ω-oracle ω| ≤ δ := le_of_not_gt hb
      exact Or.inl (by change oracle ω ≤ t+δ; change fitted ω ≤ t at h; linarith [(abs_le.mp hh).1])
  have lower : {ω | oracle ω ≤ t-δ} ⊆ {ω | fitted ω ≤ t} ∪ bad := by
    intro ω h
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · have hh : |fitted ω-oracle ω| ≤ δ := le_of_not_gt hb
      exact Or.inl (by change fitted ω ≤ t; change oracle ω ≤ t-δ at h; linarith [(abs_le.mp hh).2])
  have hi := (measureReal_mono (μ := μ) upper).trans (measureReal_union_le _ _)
  have lo := (measureReal_mono (μ := μ) lower).trans (measureReal_union_le _ _)
  change |μ.real {ω | fitted ω ≤ t} - F t| ≤ e + variation + μ.real bad
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (approxCDF (t-δ))).1],
    by linarith [(abs_le.mp (approxCDF (t+δ))).2]⟩

/-- Transfer uniform oracle CDF convergence to a fitted statistic when
their difference vanishes in probability. A Lipschitz limiting CDF
includes the standard normal. No independence between the statistics. -/
theorem fittedCDFUniformLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (oracle fitted : ℕ → Ω → ℝ) (F : ℝ → ℝ)
    (L : ℝ) (hL : 0 < L) (inc : ∀ u d : ℝ, 0 < d → F (u+d)-F u ≤ L*d)
    (approx : ∀ e : ℝ, 0 < e → ∀ᶠ n in Filter.atTop,
      ∀ u, |μ.real {ω | oracle n ω ≤ u} - F u| ≤ e)
    (close : ∀ d e : ℝ, 0 < d → 0 < e → ∀ᶠ n in Filter.atTop,
      μ.real {ω | d < |fitted n ω - oracle n ω|} ≤ e)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ t, |μ.real {ω | fitted n ω ≤ t} - F t| < ε := by
  let d := (ε/4)/L
  have hd : 0 < d := div_pos (by linarith) hL
  have scale : L*d = ε/4 := by dsimp [d]; field_simp; ring
  filter_upwards [approx (ε/4) (by linarith), close d (ε/4) hd (by linarith)] with n hn hb
  intro t
  have lo := inc (t-d) d hd
  rw [sub_add_cancel] at lo
  have bound := fittedCDFBound μ (oracle n) (fitted n) F t d (ε/4) (L*d)
    hn (inc t d hd) lo
  linarith [scale]

/-- Conditional second moment of the centered treated-arm score. In one
stratum p is the true treatment probability, m the treated mean, and w
the conditional outcome masses among treated observations. -/
theorem treatedScoreVariance {I : Type*} [Fintype I] (w y : I → ℝ)
    (p m f : ℝ) (hp : 0 < p) (mass : ∑ i, w i = 1)
    (center : ∑ i, w i*(y i-m) = 0) :
    (1-p)*(f-m)^2 + p*(∑ i, w i*(f-m+(y i-f)/p)^2) =
      (∑ i, w i*(y i-m)^2)/p + ((1-p)/p)*(f-m)^2 := by
  let d := (1-p)*(m-f)/p
  have expand i : w i*(f-m+(y i-f)/p)^2 =
      w i*(y i-m)^2/p^2 + w i*(y i-m)*(2*d/p) + w i*d^2 := by
    dsimp [d]
    field_simp [hp.ne']
    ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, ← Finset.sum_mul, center, mass]
  dsimp [d]
  field_simp [hp.ne']
  ring

/-- Conditional variance of the ATE score with the true propensity.
The two outcome errors enter one square because the same participant
contributes to both arm scores. -/
theorem contrastScoreVariance {I : Type*} [Fintype I] (w₁ w₀ y₁ y₀ : I → ℝ)
    (p m₁ m₀ f₁ f₀ : ℝ) (hp : 0 < p) (hu : p < 1)
    (mass₁ : ∑ i, w₁ i = 1) (mass₀ : ∑ i, w₀ i = 1)
    (center₁ : ∑ i, w₁ i*(y₁ i-m₁) = 0) (center₀ : ∑ i, w₀ i*(y₀ i-m₀) = 0) :
    let d := (1-p)*(f₁-m₁)+p*(f₀-m₀)
    p*(∑ i, w₁ i*((f₁-f₀)+(y₁ i-f₁)/p-(m₁-m₀))^2) +
      (1-p)*(∑ i, w₀ i*((f₁-f₀)-(y₀ i-f₀)/(1-p)-(m₁-m₀))^2) =
      (∑ i, w₁ i*(y₁ i-m₁)^2)/p + (∑ i, w₀ i*(y₀ i-m₀)^2)/(1-p) +
      d^2/(p*(1-p)) := by
  intro d
  have hq := (sub_pos.mpr hu).ne'
  have shift (w y : I → ℝ) (m : ℝ) (mass : ∑ i, w i = 1)
      (center : ∑ i, w i*(y i-m) = 0) :
      (∑ i, w i*(y i-m-d)^2) = (∑ i, w i*(y i-m)^2) + d^2 := by
    have ex i : w i*(y i-m-d)^2 = w i*(y i-m)^2 - (w i*(y i-m))*(2*d) + w i*d^2 := by ring
    simp_rw [ex]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,center,mass]
    ring
  have arm₁ i : (f₁-f₀)+(y₁ i-f₁)/p-(m₁-m₀) = (y₁ i-m₁-d)/p := by
    dsimp [d]; field_simp; ring
  have arm₀ i : (f₁-f₀)-(y₀ i-f₀)/(1-p)-(m₁-m₀) = -((y₀ i-m₀-d)/(1-p)) := by
    dsimp [d]; field_simp; ring
  simp_rw [arm₁,arm₀,neg_sq,div_pow,mul_div_assoc',← Finset.sum_div]
  rw [shift _ _ _ mass₁ center₁, shift _ _ _ mass₀ center₀]
  field_simp [hp.ne',hq]
  <;> ring

/-- Derivative along a differentiable path of observed laws in finitely
many strata. P is stratum mass, A treated mass, and Y the unconditional
treated outcome total in the stratum. The centered derivative uses
conservation of total probability. -/
theorem treatedMeanPath {I : Type*} [Fintype I]
    (P A Y : I → ℝ → ℝ) (dP dA dY : I → ℝ)
    (hp : ∀ i, HasDerivAt (P i) (dP i) 0)
    (ha : ∀ i, HasDerivAt (A i) (dA i) 0)
    (hy : ∀ i, HasDerivAt (Y i) (dY i) 0)
    (positive : ∀ i, 0 < A i 0) (conserve : ∑ i, dP i = 0) :
    let m := fun i => Y i 0 / A i 0
    let target := ∑ i, P i 0 * m i
    HasDerivAt (fun t => ∑ i, P i t * (Y i t / A i t))
      (∑ i, (dP i*(m i-target) + (P i 0/A i 0)*(dY i-m i*dA i))) 0 := by
  intro m target
  have cell i := (hp i).mul ((hy i).div (ha i) (positive i).ne')
  have eq i : dP i * (m i-target) + (P i 0/A i 0)*(dY i-m i*dA i) =
      dP i*(Y i 0/A i 0) + P i 0*((dY i*A i 0-Y i 0*dA i)/(A i 0)^2) -
        dP i*target := by
    dsimp [m]
    field_simp [(positive i).ne']
    ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, conserve, zero_mul, sub_zero]
  exact HasDerivAt.sum (fun i _ => cell i)

/-- Collect the stratum derivative into one influence-function term per
observed cell. dp is the derivative of the joint cell probability, and
a is the treatment indicator. -/
theorem treatedInfluencePairing {O : Type*} [Fintype O]
    (dp a y : O → ℝ) (invProp m target : ℝ) :
    (∑ o, dp o)*(m-target) + invProp*((∑ o, dp o*a o*y o)-m*(∑ o, dp o*a o)) =
      ∑ o, dp o*(m-target + invProp*a o*(y o-m)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  ring

/-- Every centered score on a positive finite support gives a local
probability path with the required cell derivatives. -/
theorem finiteScorePath {O : Type*} [Fintype O] (p s : O → ℝ)
    (positive : ∀ o, 0 < p o) (mass : ∑ o, p o = 1) (center : ∑ o, p o*s o = 0) :
    let path := fun (t : ℝ) o => p o + t*(p o*s o)
    (∀ᶠ t in nhds 0, ∀ o, 0 < path t o) ∧ (∀ t, ∑ o, path t o = 1) ∧
    ∀ o, HasDerivAt (fun t => path t o) (p o*s o) 0 := by
  intro path
  have deriv o : HasDerivAt (fun t => path t o) (p o*s o) 0 := by
    simpa [path] using (((hasDerivAt_id (0:ℝ)).mul_const (p o*s o)).const_add (p o))
  refine ⟨Filter.eventually_all.mpr (fun o => ?_), ?_, deriv⟩
  · exact (deriv o).continuousAt.tendsto.eventually_const_lt (by simpa [path] using positive o)
  · intro t
    simp [path, Finset.sum_add_distrib, ← Finset.mul_sum, center, mass]

/-- In the unrestricted finite-support model, two centered functions
representing the same derivatives along all centered scores coincide. -/
theorem finiteInfluenceUnique {O : Type*} [Fintype O] (p f g : O → ℝ)
    (positive : ∀ o, 0 < p o) (fc : ∑ o, p o*f o = 0) (gc : ∑ o, p o*g o = 0)
    (agree : ∀ s : O → ℝ, (∑ o, p o*s o) = 0 →
      (∑ o, p o*s o*f o) = ∑ o, p o*s o*g o) : f = g := by
  let s := fun o => f o-g o
  have h := agree s (by simp [s,mul_sub,Finset.sum_sub_distrib,fc,gc])
  have zero : (∑ o, p o*(s o)^2) = 0 := by
    calc
      _ = ∑ o, (p o*s o*f o - p o*s o*g o) := by
        apply Finset.sum_congr rfl
        intro o _
        dsimp [s]
        ring
      _ = 0 := by rw [Finset.sum_sub_distrib,h,sub_self]
  funext o
  have atCell := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (positive i).le (sq_nonneg (s i)))).mp zero o (Finset.mem_univ o)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp atCell).resolve_left (positive o).ne'))

/-- The maximum squared path derivative per unit Fisher information is
the variance of a nonconstant centered influence function. The maximizing
score is the influence function itself, admissible by finiteScorePath. -/
theorem finitePathInformationBound {O : Type*} [Fintype O] (p f : O → ℝ)
    (positive : ∀ o, 0 < p o) (center : ∑ o, p o*f o = 0)
    (nonconstant : 0 < ∑ o, p o*(f o)^2) :
    IsGreatest {r : ℝ | ∃ s : O → ℝ, (∑ o, p o*s o) = 0 ∧
      0 < ∑ o, p o*(s o)^2 ∧
      r = (∑ o, p o*f o*s o)^2 / (∑ o, p o*(s o)^2)}
      (∑ o, p o*(f o)^2) := by
  constructor
  · refine ⟨f,center,nonconstant,?_⟩
    simp_rw [mul_assoc, ← sq]
    field_simp
    ring
  · rintro r ⟨s,_,info,rfl⟩
    apply (div_le_iff₀ info).mpr
    have bound := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun o => Real.sqrt (p o)*f o) (fun o => Real.sqrt (p o)*s o)
    have term o : Real.sqrt (p o)*f o*(Real.sqrt (p o)*s o) = p o*f o*s o := by
      calc
        _ = (Real.sqrt (p o))^2*f o*s o := by ring
        _ = _ := by rw [Real.sq_sqrt (positive o).le]
    simpa only [term,mul_pow,Real.sq_sqrt (positive _).le] using bound

/-- The partially linear target minus the ATE is the covariance between
the treatment-variance weight and the effect, divided by the mean weight.
Thus heterogeneous effects can still give the ATE. -/
theorem plrTargetGap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w τ : Ω → ℝ) (hw : Integrable w μ)
    (ht : Integrable τ μ) (hwt : Integrable (fun x => w x * τ x) μ)
    (pos : 0 < ∫ x, w x ∂μ) :
    (∫ x, w x * τ x ∂μ) / (∫ x, w x ∂μ) - (∫ x, τ x ∂μ) =
      (∫ x, (w x - ∫ u, w u ∂μ) * (τ x - ∫ u, τ u ∂μ) ∂μ) / (∫ x, w x ∂μ) := by
  let a := ∫ u, w u ∂μ
  let b := ∫ u, τ u ∂μ
  change _ - b = (∫ x, (w x-a)*(τ x-b) ∂μ)/a
  simp_rw [show ∀ x, (w x-a)*(τ x-b) = w x*τ x - w x*b - a*τ x + a*b from fun x => by ring]
  have h₁ : Integrable (fun x => w x*τ x-w x*b) μ := hwt.sub (hw.mul_const b)
  have h₂ : Integrable (fun x => w x*τ x-w x*b-a*τ x) μ := h₁.sub (ht.const_mul a)
  rw [integral_add h₂ (integrable_const (a*b)),
    integral_sub h₁ (ht.const_mul a),
    integral_sub hwt (hw.mul_const b), integral_mul_const, integral_const_mul, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  dsimp [a,b] at *
  field_simp [pos.ne'] <;> ring

/-- Empirical ATE influence equation at targeted predictions: the plug-in
estimate cancels its standardization term, leaving the two arm scores. -/
theorem targetedATEEquation {I : Type*} [Fintype I]
    (w a y p q₁ q₀ : I → ℝ) (norm : ∑ i, w i = 1) :
    let ψ := ∑ i, w i * (q₁ i - q₀ i)
    (∑ i, w i * (q₁ i - q₀ i - ψ + a i*(y i-q₁ i)/p i -
      (1-a i)*(y i-q₀ i)/(1-p i))) =
      (∑ i, w i*(a i*(y i-q₁ i)/p i)) -
      ∑ i, w i*((1-a i)*(y i-q₀ i)/(1-p i)) := by
  intro ψ
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, norm, one_mul, ψ]
  simp [mul_sub, Finset.sum_sub_distrib]

/-- Conditional first and second moments of the binary-outcome oracle ATE
influence score by enumeration of the four treatment-outcome cells. -/
theorem binaryOracleMoments (p m₁ m₀ ψ : ℝ) (hp : 0 < p) (hq : p < 1) :
    let h := m₁-m₀-ψ
    let moment := fun (f : ℝ → ℝ) =>
      p*(m₁*f (h+(1-m₁)/p) + (1-m₁)*f (h-m₁/p)) +
      (1-p)*(m₀*f (h-(1-m₀)/(1-p)) + (1-m₀)*f (h+m₀/(1-p)))
    moment id = h ∧ moment (fun s => s^2) =
      h^2 + m₁*(1-m₁)/p + m₀*(1-m₀)/(1-p) := by
  dsimp
  constructor <;> field_simp [hp.ne', (sub_pos.mpr hq).ne'] <;> ring

/-- Nondegeneracy of the binary oracle score: variation in either arm
makes the conditional second moment strictly positive under overlap. -/
theorem binaryOracleSecondMomentPos (p m₁ m₀ h : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (hm₁ : m₁ ∈ Set.Icc 0 1) (hm₀ : m₀ ∈ Set.Icc 0 1)
    (varies : m₁ ∈ Set.Ioo 0 1 ∨ m₀ ∈ Set.Ioo 0 1) :
    0 < h^2 + m₁*(1-m₁)/p + m₀*(1-m₀)/(1-p) := by
  have armVar : ∀ m ∈ Set.Icc (0:ℝ) 1, 0 ≤ m*(1-m) :=
    fun m hm => mul_nonneg hm.1 (sub_nonneg.mpr hm.2)
  have armPos : ∀ m ∈ Set.Ioo (0:ℝ) 1, 0 < m*(1-m) :=
    fun m hm => mul_pos hm.1 (sub_pos.mpr hm.2)
  rcases varies with ht | hc
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (sq_nonneg h) (div_pos (armPos _ ht) hp.1))
      (div_nonneg (armVar _ hm₀) (sub_pos.mpr hp.2).le)
  · exact add_pos_of_nonneg_of_pos
      (add_nonneg (sq_nonneg h) (div_nonneg (armVar _ hm₁) hp.1.le))
      (div_pos (armPos _ hc) (sub_pos.mpr hp.2))

/-- The centered oracle score in either observed arm has a common bound
when the arm probability is at least δ and outcomes are in [0,1]. -/
theorem binaryOracleScoreBound (h y m p δ : ℝ) (hy : y ∈ Set.Icc 0 1)
    (hm : m ∈ Set.Icc 0 1) (hd : 0 < δ) (hp : δ ≤ p) :
    |h + (y-m)/p| ≤ |h| + 1/δ ∧ |h - (y-m)/p| ≤ |h| + 1/δ := by
  have residual : |y-m| ≤ 1 := abs_le.mpr
    ⟨by linarith [hy.1, hm.2], by linarith [hy.2, hm.1]⟩
  have weighted : |(y-m)/p| ≤ 1/δ := by
    rw [abs_div, abs_of_pos (hd.trans_le hp)]
    exact div_le_div₀ (by norm_num) residual hd hp
  exact ⟨(abs_add_le _ _).trans (add_le_add_left weighted _),
    (abs_sub _ _).trans (add_le_add_left weighted _)⟩

/-- For uniformly bounded oracle scores, all large-score contributions
in the Lindeberg condition vanish once the root-n threshold exceeds C. -/
theorem boundedOracleLindeberg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (C ε : ℝ) (he : 0 < ε)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ C) :
    ∀ᶠ (n : ℕ) in Filter.atTop, ∀ i,
      (∫ ω in {ω | ε*Real.sqrt n ≤ |X i ω|}, (X i ω)^2 ∂μ) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((C/ε)^2)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn i
  have threshold : C < ε*Real.sqrt n := by
    rw [mul_comm, ← div_lt_iff₀ he]
    apply Real.lt_sqrt_of_sq_lt
    exact hN.trans_le (by exact_mod_cast hn)
  have empty : μ {ω | ε*Real.sqrt n ≤ |X i ω|} = 0 := by
    have small : ∀ᵐ ω ∂μ, |X i ω| < ε*Real.sqrt n :=
      (bounded i).mono fun _ hb => hb.trans_lt threshold
    simpa only [not_lt] using ae_iff.mp small
  simp [Measure.restrict_eq_zero.mpr empty]

/-- Finite-support empirical process bound at the realized fit. The fitted
score discrepancy can depend arbitrarily on the observed cell counts. -/
theorem sameSampleScoreBound {I : Type*} [Fintype I]
    (freq prob delta : I → ℝ) (r e : ℝ) (hr : 0 ≤ r)
    (uniform : ∀ i, |delta i| ≤ e) :
    |r * ((∑ i, freq i * delta i) - ∑ i, prob i * delta i)| ≤
      (r * ∑ i, |freq i - prob i|) * e := by
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [abs_mul, abs_of_nonneg hr, mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hr
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (uniform i) (abs_nonneg _))

/-- Unobserved mass forces a large frequency discrepancy when each
profile is rare. The sample places its full mass on the observed set. -/
theorem sparseProfileDiscrepancy {I : Type*} [Fintype I] [DecidableEq I]
    (seen : Finset I) (freq prob : I → ℝ) (cap : ℝ)
    (sample : ∑ i ∈ seen, freq i = 1) (total : ∑ i, prob i = 1)
    (outside : ∀ i ∉ seen, freq i = 0) (small : ∀ i ∈ seen, prob i ≤ cap) :
    2 * (1 - seen.card * cap) ≤ ∑ i, |freq i - prob i| := by
  have mass : ∑ i ∈ seen, prob i ≤ seen.card * cap := by
    simpa using Finset.sum_le_sum small
  have inside := Finset.sum_le_sum (s := seen)
    (fun i _ => le_abs_self (freq i - prob i))
  rw [Finset.sum_sub_distrib, sample] at inside
  have other : ∑ i ∈ seenᶜ, prob i ≤ ∑ i ∈ seenᶜ, |freq i - prob i| := by
    apply Finset.sum_le_sum
    intro i hi
    simp only [outside i (Finset.mem_compl.mp hi), zero_sub, abs_neg]
    exact le_abs_self _
  have split := Finset.sum_add_sum_compl seen prob
  rw [total] at split
  rw [← Finset.sum_add_sum_compl seen (fun i => |freq i - prob i|)]
  linarith

/-- For a uniform variable rounded to the nearest grid point, split each
interval's contribution equally between its endpoints. Collecting terms
gives half weight at the two boundary points and full interior weights. -/
theorem roundedGridEndpointWeights (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (f i + f (i+1)) / 2) =
      f 0 / 2 + (∑ i ∈ Finset.range k, f (i+1)) + f (k+1) / 2 := by
  induction k with
  | zero => simp <;> ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- With the true treatment odds, using the control share to normalize
the control residual leaves this conditional bias in the ATT score. -/
theorem attControlNormalization (p t m₁ m₀ f : ℝ) (overlap : p ≠ 1) :
    p * (m₁-f) / t - (1-p) * (p/(1-p)) * (m₀-f) / (1-t)
      - p * (m₁-m₀) / t = p * (m₀-f) * (1/t - 1/(1-t)) := by
  have h : 1-p ≠ 0 := sub_ne_zero.mpr (Ne.symm overlap)
  rw [show (1-p) * (p/(1-p)) = p by field_simp]
  ring

/-- The variance numerator of a paired ATT-minus-ATE score uses the
cross product of the two scores from the same subject. The centers are
arbitrary, so the identity applies to empirical as well as true means. -/
theorem pairedEffectScoreVariance {I : Type*} [Fintype I] (att ate : I → ℝ)
    (a b : ℝ) :
    (∑ i, ((att i - ate i) - (a-b))^2) =
      (∑ i, (att i-a)^2) + (∑ i, (ate i-b)^2)
        - 2 * ∑ i, (att i-a)*(ate i-b) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- At a profile with treatment probability p, the correctly normalized
ATT numerator targets the treated share times its effect. Using a working
propensity q and control mean f leaves exactly the product below. -/
theorem attProfileDrift (p q m₁ m₀ f : ℝ) (hq : q ≠ 1) :
    p*(m₁-f) - (1-p)*(q/(1-q))*(m₀-f) - p*(m₁-m₀) =
      (p-q)*(m₀-f)/(1-q) := by
  field_simp [sub_ne_zero.mpr (Ne.symm hq)]
  ring

/-- Exact linearization of the Chapter 8 ATT ratio. The oracle term uses
the population treated share. Nuisance fitting and estimating that share
contribute separate remainders on each sample with treated subjects. -/
theorem attRatioExpansion (fitted oracle share targetShare att : ℝ)
    (hs : share ≠ 0) (ht : targetShare ≠ 0) :
    fitted / share - att =
      (oracle - share * att) / targetShare +
      (fitted - oracle) / share +
      (oracle - share * att) * (targetShare - share) / (share * targetShare) := by
  field_simp
  ring

/-- Exact fitted-minus-oracle ATT numerator for one validation observation.
For held-out predictions the last two terms have conditional mean zero
given the covariates and training sample. -/
theorem attValidationExpansion (a y p q m f : ℝ) (hp : p ≠ 1) (hq : q ≠ 1) :
    (a-(1-a)*q/(1-q))*(y-f) - (a-(1-a)*p/(1-p))*(y-m) =
      (p-q)*(m-f)/(1-q) + (a-p)*(m-f)/(1-q) +
      (1-a)*(p-q)*(y-m)/((1-q)*(1-p)) := by
  field_simp [sub_ne_zero.mpr (Ne.symm hp), sub_ne_zero.mpr (Ne.symm hq)]
  ring

/-- Conditional second moment of the two centered validation terms.
Here b multiplies the treatment residual and c multiplies the untreated
outcome residual. The untreated binary outcome has mean m. -/
theorem attValidationSecondMoment (p m b c : ℝ) :
    p*((1-p)*b)^2 + (1-p)*(m*(-p*b+c*(1-m))^2 +
      (1-m)*(-p*b-c*m)^2) =
      p*(1-p)*b^2 + (1-p)*m*(1-m)*c^2 := by
  ring

/-- The centered ATT validation error is controlled by squared errors of
both nuisance fits under a common lower bound on control probabilities. -/
theorem attValidationVarianceBound (p q m f δ : ℝ) (hδ : 0 < δ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (control : δ ≤ 1-p) (fit : δ ≤ 1-q) :
    p*(1-p)*((m-f)/(1-q))^2 +
      (1-p)*m*(1-m)*((p-q)/((1-q)*(1-p)))^2 ≤
      (m-f)^2/(4*δ^2) + (p-q)^2/(4*δ^3) := by
  have hp' := hδ.trans_le control
  have hq' := hδ.trans_le fit
  have vp : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have vm : m*(1-m) ≤ 1/4 := by nlinarith [sq_nonneg (m-1/2)]
  have sq : δ^2 ≤ (1-q)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr fit) (show 0 ≤ (1-q)+δ by linarith)]
  have cube : δ^3 ≤ (1-q)^2*(1-p) := by
    calc
      δ^3 = δ^2*δ := by ring
      _ ≤ _ := mul_le_mul sq control hδ.le (sq_nonneg _)
  have first : p*(1-p)/(1-q)^2 ≤ 1/(4*δ^2) := by
    apply (div_le_div_of_nonneg_left (mul_nonneg hp.1 hp'.le) (by positivity) sq).trans
    calc
      _ ≤ (1/4)/δ^2 := div_le_div_of_nonneg_right vp (sq_nonneg _)
      _ = _ := by ring
  have second : m*(1-m)/((1-q)^2*(1-p)) ≤ 1/(4*δ^3) := by
    apply (div_le_div_of_nonneg_left (mul_nonneg hm.1 (sub_nonneg.mpr hm.2)) (by positivity) cube).trans
    calc
      _ ≤ (1/4)/δ^3 := div_le_div_of_nonneg_right vm (by positivity)
      _ = _ := by ring
  convert add_le_add (mul_le_mul_of_nonneg_right first (sq_nonneg (m-f)))
    (mul_le_mul_of_nonneg_right second (sq_nonneg (p-q))) using 1 <;>
    field_simp [hp'.ne',hq'.ne',hδ.ne'] <;> ring

/-- Full conditional squared error of the fitted ATT numerator. The treated
outcome drops out, so only the control outcome distribution enters. -/
theorem attScoreMeanSquare (p q m f : ℝ) (hp : p < 1) (hq : q < 1) :
    let change := fun a y => (a-(1-a)*q/(1-q))*(y-f) -
      (a-(1-a)*p/(1-p))*(y-m)
    let drift := (p-q)*(m-f)/(1-q)
    let b := (m-f)/(1-q)
    let c := (p-q)/((1-q)*(1-p))
    ∀ treatedOutcome : ℝ,
      p*(change 1 treatedOutcome)^2 + (1-p)*(m*(change 0 1)^2+(1-m)*(change 0 0)^2) =
        drift^2 + p*(1-p)*b^2 + (1-p)*m*(1-m)*c^2 := by
  intro change drift b c yt
  have cell (a y : ℝ) : change a y = drift + (a-p)*b + (1-a)*c*(y-m) := by
    rw [show change a y = _ from attValidationExpansion a y p q m f hp.ne hq.ne]
    dsimp [drift,b,c]
    ring
  rw [cell,cell,cell]
  ring

/-- At w1=w2=0, w4=5, the true untreated log odds at w3=0,2,4
are 0, 1/2, 1. With k=exp(1/2), the three probabilities cannot lie
on one line, as a Gaussian main-plus-pairwise-interaction fit requires. -/
theorem controlMeanNotAffine (k : ℝ) (hk : 1 < k) :
    ¬ ∃ a b : ℝ, a = 1/2 ∧ a + 2*b = k/(1+k) ∧
      a + 4*b = k^2/(1+k^2) := by
  rintro ⟨a,b,h₀,h₂,h₄⟩
  have h : (1/2 : ℝ) - 2*(k/(1+k)) + k^2/(1+k^2) = 0 := by linarith
  field_simp [show 1+k ≠ 0 by linarith, show 1+k^2 ≠ 0 by positivity] at h
  nlinarith [pow_pos (sub_pos.mpr hk) 3]

/-- Rescaling NNLS predictions to make the weights sum to one adds a
quadratic validation loss when the raw fit is stationary along its ray. -/
theorem ensembleNormalizationLoss {I : Type*} [Fintype I] (y z w : I → ℝ)
    (scale : ℝ) (stationary : ∑ i, w i * z i * (z i - y i) = 0) :
    (∑ i, w i * (scale*z i-y i)^2) = (∑ i, w i * (z i-y i)^2) +
      (scale-1)^2 * ∑ i, w i * z i^2 := by
  have h : ∀ i, w i*(scale*z i-y i)^2 = w i*(z i-y i)^2 +
      (scale-1)^2*(w i*z i^2) + (2*(scale-1))*(w i*z i*(z i-y i)) := by
    intro i
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, stationary]
  ring

/-- Two binary validation outcomes both equal one. The candidate columns
are (0.1,0) and (0,1). NNLS interpolates; its normalized predictions lose
to the second candidate under the same squared-error criterion. -/
theorem normalizedEnsembleCounterexample :
    let loss := fun a b : ℝ => ((a/10-1)^2 + (b-1)^2)/2
    loss 10 1 = 0 ∧ loss (10/11) (1/11) > loss 0 1 := by
  norm_num

/-- Binary outcome noise and excess prediction risk at one profile. -/
theorem binaryPredictionRisk (m f : ℝ) :
    m*(1-f)^2 + (1-m)*f^2 = m*(1-m)+(f-m)^2 := by ring

/-- A simultaneous upper bound on the changes in candidate residual
cross products from validation to a new population also bounds the
change for any convex combination, including validation-selected weights. -/
theorem ensembleRiskTransfer {J : Type*} [Fintype J] (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (unit : ∑ j, w j = 1)
    (change : J → J → ℝ) (ε : ℝ) (bound : ∀ j k, change j k ≤ ε) :
    (∑ j, ∑ k, w j * w k * change j k) ≤ ε := by
  calc
    _ ≤ ∑ j, ∑ k, w j * w k * ε := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (bound j k) (mul_nonneg (hw j) (hw k))
    _ = ε := by simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, unit, one_mul]

/-- Chapter 8's estimated treated-share correction changes the squared
score sum by a treatment-variation term and a score-treatment cross term.
Here score is the numerator contribution divided by the empirical share. -/
theorem attShareVarianceCorrection {I : Type*} [Fintype I]
    (score arm : I → ℝ) (share att : ℝ) :
    (∑ i, (score i - arm i / share * att)^2) -
      (∑ i, (score i - att)^2) =
    att^2 * (∑ i, (arm i / share - 1)^2) -
      2 * att * (∑ i, (score i - att) * (arm i / share - 1)) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end CausalEconometrics.Influence
namespace CausalEconometrics.Influence
open MeasureTheory
/-- Fold errors may be dependent and weights may depend on the partition.
When their squared weights sum to at most one, the full squared error is
bounded by the sum of the fold squared errors. -/
theorem finiteFoldTail {Ω F : Type*} [MeasurableSpace Ω] [Fintype F]
    (μ : Measure Ω) (w err : F → Ω → ℝ) (budget : F → ℝ)
    (norm : ∀ ω, ∑ k, (w k ω)^2 ≤ 1) :
    μ {ω | (∑ k, budget k) < (∑ k, w k ω * err k ω)^2} ≤
      ∑ k, μ {ω | budget k < (err k ω)^2} := by
  apply le_trans (measure_mono (t := ⋃ k, {ω | budget k < (err k ω)^2}) ?_)
    (measure_iUnion_fintype_le μ _)
  intro ω h
  apply Set.mem_iUnion.mpr
  by_contra! small
  have each (k : F) : (err k ω)^2 ≤ budget k := le_of_not_gt (small k)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => w k ω) (fun k => err k ω)
  have bound := mul_le_mul_of_nonneg_right (norm ω)
    (Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (err k ω)))
  simp only [one_mul] at bound
  exact (not_lt_of_ge (cs.trans (bound.trans (Finset.sum_le_sum fun k _ => each k)))) h
end CausalEconometrics.Influence
namespace CausalEconometrics.Influence
open MeasureTheory
open scoped ENNReal
/-- Integrate a fixed-fit validation bound on good training samples and
charge the exceptional training samples their full probability. -/
theorem trainingValidationTail {T V : Type*} [MeasurableSpace T] [MeasurableSpace V]
    (train : Measure T) (valid : Measure V) [IsProbabilityMeasure train]
    [IsProbabilityMeasure valid] (failure : Set (T × V)) (bad : Set T)
    (hf : MeasurableSet failure) (hb : MeasurableSet bad) (q : ℝ≥0∞)
    (good : ∀ t ∉ bad, valid (Prod.mk t ⁻¹' failure) ≤ q) :
    (train.prod valid) failure ≤ train bad + q := by
  classical
  rw [Measure.prod_apply hf]
  calc
    _ ≤ ∫⁻ t, bad.indicator (fun _ => (1 : ℝ≥0∞)) t + q ∂train := by
      apply lintegral_mono
      intro t
      by_cases h : t ∈ bad
      · simp only [Set.indicator_of_mem h]
        exact (prob_le_one).trans (le_self_add)
      · simpa [Set.indicator_of_not_mem h] using good t h
    _ = _ := by
      rw [lintegral_add_left (measurable_const.indicator hb)]
      simp [lintegral_indicator hb]
end CausalEconometrics.Influence
namespace CausalEconometrics.Influence
/-- The conditional PLR score at working regressions separates effect
heterogeneity from nuisance drift for binary treatment. -/
theorem heterogeneousPLRDrift (p m1 m0 θ dl dp : ℝ) :
    let l := p*m1+(1-p)*m0
    let q := p+dp
    p*(1-q)*(m1-(l+dl)-θ*(1-q)) +
      (1-p)*(-q)*(m0-(l+dl)-θ*(-q)) =
      p*(1-p)*(m1-m0-θ) + dp*(dl-θ*dp) := by
  dsimp
  ring
end CausalEconometrics.Influence
namespace CausalEconometrics.Influence
/-- With correct outcome regression the residual-on-residual target is
attenuated by the mean squared propensity error. -/
theorem plrAttenuation {I : Type*} [Fintype I] (mass v gain dp : I → ℝ)
    (θ : ℝ) (ident : ∑ i, mass i*(v i+(dp i)^2) ≠ 0)
    (score : ∑ i, mass i*(v i*(gain i-θ)-θ*(dp i)^2) = 0) :
    θ = (∑ i, mass i*v i*gain i)/(∑ i, mass i*(v i+(dp i)^2)) := by
  apply (eq_div_iff ident).mpr
  have split (i : I) : mass i*(v i*(gain i-θ)-θ*(dp i)^2) =
      mass i*v i*gain i-θ*(mass i*(v i+(dp i)^2)) := by ring
  simp_rw [split, Finset.sum_sub_distrib, ← Finset.mul_sum] at score
  linarith
end CausalEconometrics.Influence
