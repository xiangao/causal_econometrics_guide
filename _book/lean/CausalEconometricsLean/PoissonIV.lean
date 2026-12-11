import Mathlib

namespace CausalEconometrics.PoissonIV

/-- Equations 10–11. F gives the probability of the observed binary arm,
as a function of the latent index. Its signed slope is the density for
the treated arm and the negative density for the control arm. -/
theorem terzaTangent (F : ℝ → ℝ) (η slope : ℝ) (hp : 0 < F η)
    (h : HasDerivAt F slope η) :
    HasDerivAt (fun r : ℝ => r^2/2 + Real.log (F (η+r)) - Real.log (F η))
      (slope/F η) 0 := by
  have inner := (hasDerivAt_id (0:ℝ)).const_add η
  have hη : HasDerivAt F slope (η+0) := by simpa using h
  have shifted := hη.comp 0 (by simpa using inner : HasDerivAt (fun r : ℝ => η+r) 1 0)
  have quad := ((hasDerivAt_id (0:ℝ)).pow 2).div_const 2
  simpa [Function.comp_def] using (quad.add (shifted.log (by simpa [Function.comp_def] using hp.ne'))).sub_const (Real.log (F η))

/-- At zero dependence the Taylor remainder is zero in either arm. -/
theorem terzaNull (F : ℝ → ℝ) (η gr : ℝ) :
    (0:ℝ)^2/2 + Real.log (F (η+0)) - Real.log (F η) - 0*gr = 0 := by simp

theorem logitResidual (d p : ℝ) (lo : 0 < p) (hi : p < 1) :
    d*(p*(1-p))/p - (1-d)*(p*(1-p))/(1-p) = d-p := by
  field_simp [lo.ne', (sub_pos.mpr hi).ne']
  ring

private theorem aboveTangent (f g k : ℝ → ℝ) (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (k x) x) (pos : ∀ x, 0 < k x) (r : ℝ) (hr : r ≠ 0) :
    f 0 + g 0*r < f r := by
  have first : deriv f = g := funext fun x => (df x).deriv
  have cv := strictConvexOn_univ_of_deriv2_pos
    (continuous_iff_continuousAt.mpr fun x => (df x).continuousAt) (fun x => by
      change 0 < deriv (deriv f) x
      rw [first, (dg x).deriv]
      exact pos x)
  rcases lt_or_gt_of_ne hr with h | h
  · have hs := cv.slope_lt_of_hasDerivAt (Set.mem_univ r) (Set.mem_univ 0) h (df 0)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · have hs := cv.lt_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ r) h (df 0)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

/-- Equation 12b for nonzero dependence, assuming the stated curvature
bounds. Applying strict convexity to f and to x²/2-f handles both signs. -/
theorem curvatureRemainder (f g k : ℝ → ℝ) (df : ∀ x, HasDerivAt f (g x) x)
    (dg : ∀ x, HasDerivAt g (k x) x) (bounds : ∀ x, 0 < k x ∧ k x < 1)
    (r : ℝ) (hr : r ≠ 0) :
    0 < f r-f 0-g 0*r ∧ f r-f 0-g 0*r < r^2/2 := by
  have lo := aboveTangent f g k df dg (fun x => (bounds x).1) r hr
  have hi := aboveTangent (fun x => x^2/2-f x) (fun x => x-g x) (fun x => 1-k x)
    (fun x => by
      convert (((hasDerivAt_id x).pow 2).div_const 2).sub (df x) using 1
      simp)
    (fun x => (hasDerivAt_id x).sub (dg x)) (fun x => sub_pos.mpr (bounds x).2) r hr
  constructor <;> linarith

/-- The quotient rule for the inverse Mills ratio, using the normal density
score and the derivative of its cumulative probability at the index. -/
theorem millsDerivative (φ Φ : ℝ → ℝ) (u : ℝ)
    (density : HasDerivAt φ (-u * φ u) u) (cdf : HasDerivAt Φ (φ u) u)
    (positive : 0 < Φ u) :
    HasDerivAt (fun x => φ x / Φ x) (-(φ u / Φ u) * (u + φ u / Φ u)) u := by
  convert density.div cdf positive.ne' using 1
  field_simp
  ring

/-- Primitives of the gap to the truncation point and the centered square,
each weighted by the standard normal density. -/
theorem truncatedPrimitives (φ Φ : ℝ → ℝ) (u m x : ℝ)
    (density : HasDerivAt φ (-x * φ x) x) (cdf : HasDerivAt Φ (φ x) x) :
    HasDerivAt (fun t => u * Φ t + φ t) ((u-x)*φ x) x ∧
    HasDerivAt (fun t => (1+m^2)*Φ t + (2*m-t)*φ t) ((x-m)^2*φ x) x := by
  constructor
  · convert (cdf.const_mul u).add density using 1 <;> ring
  · convert (cdf.const_mul (1+m^2)).add
      (((hasDerivAt_id x).const_sub (2*m)).mul density) using 1 <;> simp only [id_eq] <;> ring

open MeasureTheory Set

/-- Both truncated integrals are strictly positive. Below min u m the
distance to u and the squared distance to m are simultaneously positive. -/
theorem truncatedPositive (φ : ℝ → ℝ) (u m : ℝ) (pos : ∀ x, 0 < φ x)
    (gap : IntegrableOn (fun x => (u-x)*φ x) (Iic u))
    (square : IntegrableOn (fun x => (x-m)^2*φ x) (Iic u)) :
    0 < ∫ x in Iic u, (u-x)*φ x ∧ 0 < ∫ x in Iic u, (x-m)^2*φ x := by
  have bound : 0 < volume (Iio (min u m)) := isOpen_Iio.measure_pos _ nonempty_Iio
  constructor
  · apply (setIntegral_pos_iff_support_of_nonneg_ae _ gap).2
    · apply bound.trans_le (measure_mono ?_)
      intro x hx
      have hu := lt_of_lt_of_le hx (min_le_left u m)
      exact ⟨(mul_pos (sub_pos.mpr hu) (pos x)).ne', hu.le⟩
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iic (a := u))] with x hx
      exact mul_nonneg (sub_nonneg.mpr hx) (pos x).le
  · apply (setIntegral_pos_iff_support_of_nonneg_ae _ square).2
    · apply bound.trans_le (measure_mono ?_)
      intro x hx
      have hm := lt_of_lt_of_le hx (min_le_right u m)
      exact ⟨mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hm.ne)) (pos x).ne',
        le_trans hx.le (min_le_left u m)⟩
    · exact Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (pos x).le

open Filter
open scoped Topology

/-- Derive both strict Mills derivative bounds from the normal score,
integrability of the truncated moments, and zero primitive limits. -/
theorem millsStrict (φ Φ : ℝ → ℝ) (u : ℝ) (pos : ∀ x, 0 < φ x) (prob : 0 < Φ u)
    (density : ∀ x, HasDerivAt φ (-x * φ x) x) (cdf : ∀ x, HasDerivAt Φ (φ x) x)
    (gap : IntegrableOn (fun x => (u-x)*φ x) (Iic u))
    (square : ∀ m : ℝ, IntegrableOn (fun x => (x-m)^2*φ x) (Iic u))
    (leftGap : Tendsto (fun x => u * Φ x + φ x) atBot (𝓝 0))
    (leftSquare : ∀ m : ℝ, Tendsto (fun x => (1+m^2)*Φ x + (2*m-x)*φ x) atBot (𝓝 0)) :
    let s := deriv (fun x => φ x / Φ x) u;
    -1 < s ∧ s < 0 := by
  let r := φ u / Φ u
  have hr : r * Φ u = φ u := div_mul_cancel₀ _ prob.ne'
  have hpos := truncatedPositive φ u (-r) pos gap (square _)
  have prim := fun x => truncatedPrimitives φ Φ u (-r) x (density x) (cdf x)
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => (prim x).1) gap leftGap,
      integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => (prim x).2) (square _) (leftSquare _)] at hpos
  dsimp only
  rw [(millsDerivative φ Φ u (density u) (cdf u) prob).deriv]
  change -1 < -r*(u+r) ∧ -r*(u+r) < 0
  rcases hpos with ⟨hgap, hsq⟩
  simp only [sub_zero] at hgap hsq
  rw [← hr] at hgap hsq
  constructor
  · apply lt_of_mul_lt_mul_right (a := Φ u) _ prob.le
    nlinarith only [hsq]
  · have hsum : 0 < u+r := by
      apply lt_of_mul_lt_mul_right (a := Φ u) _ prob.le
      nlinarith only [hgap]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (pos u) prob)) hsum

open ProbabilityTheory

/-- Density score and strict positivity of the standard normal density
and its lower-tail probability at every finite index. -/
theorem standardNormalScore (u : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-u * gaussianPDFReal 0 1 u) u ∧
    0 < gaussianPDFReal 0 1 u ∧ 0 < ∫ x in Iic u, gaussianPDFReal 0 1 x := by
  have pos := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  refine ⟨?_, pos u, ?_⟩
  · simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    convert ((((hasDerivAt_id u).pow 2).neg.div_const 2).exp.const_mul
      (Real.sqrt (2 * Real.pi))⁻¹) using 1 <;> simp [id_eq] <;> ring
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (pos x).le)
      (integrable_gaussianPDFReal 0 1).integrableOn).2
    apply (isOpen_Iio.measure_pos volume (nonempty_Iio : (Iio u).Nonempty)).trans_le
    exact measure_mono fun x hx => ⟨(pos x).ne', le_of_lt (show x < u from hx)⟩

theorem standardNormalCDFDerivative (u : ℝ) :
    HasDerivAt (fun t => ∫ x in Iic t, gaussianPDFReal 0 1 x) (gaussianPDFReal 0 1 u) u := by
  have hi := integrable_gaussianPDFReal 0 1
  have hc : Continuous (gaussianPDFReal 0 1) :=
    continuous_iff_continuousAt.mpr fun t => (standardNormalScore t).1.continuousAt
  have h := intervalIntegral.integral_hasDerivAt_right (a := u) (b := u)
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  convert h.add_const (∫ x in Iic u, gaussianPDFReal 0 1 x) using 1
  funext t
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  abel

/-- Both moment integrands used in the Mills argument are absolutely
integrable even on the whole real line. -/
theorem standardNormalMoments (u m : ℝ) :
    Integrable (fun x => (u-x)*gaussianPDFReal 0 1 x) ∧
    Integrable (fun x => (x-m)^2*gaussianPDFReal 0 1 x) := by
  have half : (0:ℝ) < 1/2 := by norm_num
  have moments (n : ℕ) : Integrable (fun x : ℝ => x^n * gaussianPDFReal 0 1 x) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq half (s := (n : ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg n) : (-1:ℝ) < n)
    simp only [Real.rpow_natCast] at h
    convert h.const_mul (Real.sqrt (2*Real.pi))⁻¹ using 1
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [show -(x^2)/2 = -(1/2:ℝ)*x^2 by ring]
    ring
  have first : Integrable (fun x : ℝ => x*gaussianPDFReal 0 1 x) := by simpa using moments 1
  have base := integrable_gaussianPDFReal 0 1
  constructor
  · convert (base.const_mul u).sub first using 1
    funext x
    simp [sub_mul]
  · convert ((moments 2).sub (first.const_mul (2*m))).add (base.const_mul (m^2)) using 1
    funext x
    dsimp
    ring

/-- The standard normal inverse Mills derivative lies strictly between
minus one and zero at every finite index. -/
theorem standardNormalMillsStrict (u : ℝ) :
    let s := deriv (fun t => gaussianPDFReal 0 1 t / ∫ x in Iic t, gaussianPDFReal 0 1 x) u;
    -1 < s ∧ s < 0 := by
  let φ := gaussianPDFReal 0 1
  let Φ := fun t => ∫ x in Iic t, φ x
  have F : Tendsto Φ atBot (𝓝 0) := by
    convert tendsto_cdf_atBot (gaussianReal 0 1) using 1
    funext t
    rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (standardNormalScore t).2.2.le]
  have decay (s : ℝ) :
      Tendsto (fun t : ℝ => |t|^s * φ t) atBot (𝓝 0) := by
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
      (by norm_num : (0:ℝ) < 1/2) s).mono_left atBot_le_cocompact
    convert h.const_mul (Real.sqrt (2*Real.pi))⁻¹ using 1
    · funext t
      simp only [φ, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [show -(t^2)/2 = -(1/2:ℝ)*t^2 by ring]
      ring
    · ring
  have d : Tendsto φ atBot (𝓝 0) := by simpa using decay 0
  have xd : Tendsto (fun t : ℝ => t*φ t) atBot (𝓝 0) := by
    have h := (decay 1).neg
    simp only [neg_zero, Real.rpow_one] at h
    apply h.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with t ht
    simp [abs_of_neg ht]
  apply millsStrict φ Φ u (fun x => (standardNormalScore x).2.1)
    (standardNormalScore u).2.2 (fun x => (standardNormalScore x).1) standardNormalCDFDerivative
    (standardNormalMoments u 0).1.integrableOn (fun m => (standardNormalMoments u m).2.integrableOn)
  · simpa using (F.const_mul u).add d
  · intro m
    simpa [sub_mul] using ((F.const_mul (1+m^2)).add ((d.const_mul (2*m)).sub xd))

/-- Equation 12b in signed-index coordinates. Use (η,r) for treatment
and (-η,-r) for control, since the control probability is Φ(-η). -/
theorem terzaNormalRemainder (η r : ℝ) (hr : r ≠ 0) :
    let Φ := fun t => ∫ x in Iic t, gaussianPDFReal 0 1 x;
    let e := r^2/2 + Real.log (Φ (η+r)) - Real.log (Φ η) -
      gaussianPDFReal 0 1 η / Φ η * r;
    0 < e ∧ e < r^2/2 := by
  let Φ := fun t => ∫ x in Iic t, gaussianPDFReal 0 1 x
  let mills := fun t => gaussianPDFReal 0 1 t / Φ t
  have shift (x : ℝ) : HasDerivAt (fun t : ℝ => η+t) 1 x :=
    (hasDerivAt_id x).const_add η
  have df (x : ℝ) : HasDerivAt (fun t : ℝ => t^2/2 + Real.log (Φ (η+t)))
      (x + mills (η+x)) x := by
    have hlog := ((standardNormalCDFDerivative (η+x)).log (standardNormalScore (η+x)).2.2.ne').comp x (shift x)
    convert (((hasDerivAt_id x).pow 2).div_const 2).add hlog using 1
    simp [mills, Φ]
  have dg (x : ℝ) : HasDerivAt (fun t : ℝ => t + mills (η+t)) (1 + deriv mills (η+x)) x := by
    have hd : DifferentiableAt ℝ mills (η+x) := (standardNormalScore (η+x)).1.differentiableAt.div
      (standardNormalCDFDerivative (η+x)).differentiableAt (standardNormalScore (η+x)).2.2.ne'
    simpa using (hasDerivAt_id x).add (hd.hasDerivAt.comp x (shift x))
  have bounds (x : ℝ) : 0 < 1 + deriv mills (η+x) ∧ 1 + deriv mills (η+x) < 1 := by
    obtain ⟨a,b⟩ := standardNormalMillsStrict (η+x)
    change -1 < deriv mills (η+x) at a
    change deriv mills (η+x) < 0 at b
    constructor <;> linarith
  simpa [Φ, mills] using curvatureRemainder _ _ _ df dg bounds r hr

/-- Equation 14 within a fixed instrument-history and individual-effect
stratum. Regressor indices may depend on both period errors. -/
theorem panelRatioMoment {A : Type*} [Fintype A]
    (p ys yt xs xt us ut : A → ℝ) (η z : ℝ)
    (hs : ∀ a, ys a = η * Real.exp (xs a) * us a)
    (ht : ∀ a, yt a = η * Real.exp (xt a) * ut a)
    (means : ∑ a, p a * ut a = ∑ a, p a * us a) :
    (∑ a, p a * (z * (yt a / Real.exp (xt a) - ys a / Real.exp (xs a)))) = 0 := by
  have term (a : A) : p a * (z * (yt a / Real.exp (xt a) - ys a / Real.exp (xs a))) =
      (p a * ut a - p a * us a) * (z * η) := by
    rw [ht, hs]
    field_simp
    ring
  simp_rw [term]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, means, sub_self, zero_mul]

/-- Two independent Bernoulli logit observations conditional on the
indices: among discordant pairs the unit intercept drops out. -/
theorem discordantLogit (a x₁ x₂ : ℝ) :
    let prob := fun t : ℝ => Real.exp t / (1 + Real.exp t)
    let p := prob (a+x₁)
    let q := prob (a+x₂)
    (p*(1-q))/(p*(1-q)+(1-p)*q) =
      Real.exp x₁ / (Real.exp x₁ + Real.exp x₂) := by
  dsimp only
  simp_rw [Real.exp_add]
  field_simp <;> ring <;> positivity

/-- The exact Terza multiplier on an observed latent-normal arm is an
exponential factor times the shifted-normal mass of that arm, divided by
its original mass. The region may be either half-line. -/
theorem terzaArmIntegral (arm : Set ℝ) (rho : ℝ)
    (positive : 0 < ∫ x in arm, gaussianPDFReal 0 1 x) :
    (∫ x in arm, Real.exp (rho*x) * gaussianPDFReal 0 1 x) /
      (∫ x in arm, gaussianPDFReal 0 1 x) =
    Real.exp (rho^2/2) *
      ((∫ x in arm, gaussianPDFReal rho 1 x) / (∫ x in arm, gaussianPDFReal 0 1 x)) := by
  have tilt (x : ℝ) : Real.exp (rho*x) * gaussianPDFReal 0 1 x =
      Real.exp (rho^2/2) * gaussianPDFReal rho 1 x := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_left_comm, mul_left_comm (Real.exp (rho^2/2)), ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  simp_rw [tilt]
  rw [integral_const_mul]
  field_simp [positive.ne']

/-- For positive unit totals the log-intercept score gives a unique finite
intercept. With a zero count total, lowering the intercept strictly improves
the unit log likelihood at every finite value. -/
theorem poissonUnitIntercept (total exposure : ℝ) (pos : 0 < exposure) :
    (0 < total → ∀ a, total - Real.exp a * exposure = 0 ↔
      a = Real.log (total/exposure)) ∧
    (total = 0 → ∀ a b : ℝ, b < a →
      total*a - Real.exp a*exposure < total*b - Real.exp b*exposure) := by
  constructor
  · intro hy a
    have h := div_pos hy pos
    rw [sub_eq_zero, eq_comm, ← eq_div_iff pos.ne', ← Real.exp_log h]
    simp
  · rintro rfl a b h
    simpa using mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr h) pos

/-- In a fixed instrument-history stratum, multiplying the ratio difference
by the earlier index leaves a covariance term even when the errors have
equal means. Here m can in particular be the conditional mean multiplier. -/
theorem panelWeightedDifference {A : Type*} [Fintype A]
    (p index ut us : A → ℝ) (m : ℝ)
    (equalMeans : ∑ i, p i * ut i = ∑ i, p i * us i) :
    ∑ i, p i * index i * (ut i - us i) =
      ∑ i, p i * (index i - m) * (ut i - us i) := by
  have zeroMean : ∑ i, p i * (ut i - us i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, equalMeans, sub_self]
  calc
    _ = ∑ i, (p i * (index i - m) * (ut i - us i) + m * (p i * (ut i - us i))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, zeroMean, mul_zero, add_zero]

end CausalEconometrics.PoissonIV
