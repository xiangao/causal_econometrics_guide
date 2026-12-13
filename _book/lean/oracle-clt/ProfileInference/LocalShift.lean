import ProfileInference.LocalLaw

/-! Regularity uses weak convergence after centering at the moving
target. No convergence of finite-sample means or variances is assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}

def centered (D : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) :=
  Real.sqrt n * (D n ω - θ)

def shift (T : (Z → ℝ) → ℝ) (s : Z → ℝ) (h : ℝ) (n : ℕ) :=
  Real.sqrt n * (T (tilt s (step h n)) - T (fun _ => 1))

def moving (D : ℕ → Ω → ℝ) (T : (Z → ℝ) → ℝ) (s : Z → ℝ) (h : ℝ)
    (n : ℕ) (ω : Ω) := centered D (T (tilt s (step h n))) n ω

structure RegularAlong (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → Z)
    (T : (Z → ℝ) → ℝ) (D : ℕ → Ω → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L]
    (s : Z → ℝ) : Prop where
  meas : ∀ n, Measurable (D n)
  limit : ∀ h : ℝ, TendstoInDistribution (moving D T s h) atTop id (localLaw P U s h) L

def Regular (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Z) (U : ℕ → Ω → Z)
    (T : (Z → ℝ) → ℝ) (D : ℕ → Ω → ℝ) (L : Measure ℝ) [IsProbabilityMeasure L] :=
  ∀ s : Z → ℝ, Score μ s → RegularAlong P U T D L s

variable {T : (Z → ℝ) → ℝ} {D : ℕ → Ω → ℝ} {L : Measure ℝ} [IsProbabilityMeasure L]

omit [MeasurableSpace Z] in
theorem shiftLimit {d : ℝ} (der : HasDerivAt (fun t => T (tilt s t)) d 0) (h : ℝ) :
    Tendsto (shift T s h) atTop (𝓝 (h*d)) := by
  have zero : tilt s 0 = fun _ => 1 := by ext; simp [tilt]
  by_cases he : h = 0
  · subst h
    unfold shift step
    simp [zero]
  have lim : Tendsto (step h) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨stepZero h,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero he (by positivity : Real.sqrt n ≠ 0)
  apply (((hasDerivAt_iff_tendsto_slope_zero.mp der).comp lim).const_mul h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,zero_add,smul_eq_mul,shift,zero,step]
  field_simp

open scoped BoundedContinuousFunction

theorem boundedTest (G : ℝ →ᵇ ℝ) : Test (fun x => G x) :=
  ⟨G.continuous.measurable,‖G‖+1,by positivity,fun x => by
    rw [← Real.norm_eq_abs]
    exact (G.norm_coe_le_norm x).trans (by linarith)⟩

theorem weakMean {X : ℕ → Ω → ℝ} {Q : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (Q n)]
    (weak : TendstoInDistribution X atTop id Q L) (G : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (X n ω) ∂Q n) atTop (𝓝 (∫ x, G x ∂L)) :=
  (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    weak.forall_aemeasurable weak.aemeasurable_limit).mp weak G

theorem RegularAlong.nullMean (r : RegularAlong P U T D L s) (a : Sample P μ U)
    (hs : Score μ s) (G : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, G (centered D (T (fun _ => 1)) n ω) ∂P)
      atTop (𝓝 (∫ x, G x ∂L)) := by
  apply (weakMean (r.limit 0) G).congr
  intro n
  rw [localZero a hs]
  simp only [moving,step,zero_div,show tilt s 0 = fun _ => 1 by ext; simp [tilt]]

omit [MeasurableSpace Z] in
theorem RegularAlong.movedMean (r : RegularAlong P U T D L s)
    {d : ℝ} (der : HasDerivAt (fun t => T (tilt s t)) d 0)
    (h : ℝ) (G : ℝ →ᵇ ℝ) (lip : ∀ x y, |G x - G y| ≤ |x-y|) :
    Tendsto (fun n => ∫ ω, G (centered D (T (fun _ => 1)) n ω) ∂localLaw P U s h n)
      atTop (𝓝 (∫ x, G (x+h*d) ∂L)) := by
  let V := G.compContinuous (⟨fun x => x+h*d,by fun_prop⟩ : C(ℝ,ℝ))
  have l := weakMean (r.limit h) V
  let X := fun n ω => G (centered D (T (fun _ => 1)) n ω)
  let Y := fun n ω => V (moving D T s h n ω)
  let Q := localLaw P U s h
  have bound (n) : |(∫ ω, X n ω ∂Q n) - ∫ ω, Y n ω ∂Q n| ≤ |shift T s h n - h*d| := by
    have mc (c : ℝ) : Measurable (centered D c n) :=
      measurable_const.mul ((r.meas n).sub measurable_const)
    have ix : Integrable (X n) (Q n) := ((boundedTest G).comp (mc _)).int
    have iy : Integrable (Y n) (Q n) := ((boundedTest V).comp (mc _)).int
    rw [← integral_sub ix iy,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const |shift T s h n - h*d|) ?_).trans
      (by simp)
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    refine (lip (centered D (T (fun _ => 1)) n ω) (moving D T s h n ω+h*d)).trans ?_
    unfold moving centered shift
    apply le_of_eq
    congr 1
    ring
  have lim := tendsto_iff_dist_tendsto_zero.mp (shiftLimit der h)
  simp only [Real.dist_eq] at lim
  have small : Tendsto (fun n => (∫ ω, X n ω ∂Q n) - ∫ ω, Y n ω ∂Q n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) bound lim
  change Tendsto (fun n => ∫ ω, Y n ω ∂Q n) atTop (𝓝 (∫ x, G (x+h*d) ∂L)) at l
  simpa only [sub_add_cancel,zero_add] using small.add l

end
end CausalEconometrics.Efficiency
