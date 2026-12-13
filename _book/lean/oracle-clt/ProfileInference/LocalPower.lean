import ProfileInference.LocalFourier

/-! Separate the characteristic function of the original sum from
the change of law. The product of n small corrections converges to
the characteristic function of a deterministic translation. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}
open Complex

private theorem scaledDerivative {G : ℝ → ℂ} {c : ℂ}
    (der : HasDerivAt G c 0) (zero : G 0 = 0) (h : ℝ) :
    Tendsto (fun n : ℕ => (n:ℂ) * (↑(step h n) * G (step 1 n))) atTop (𝓝 (↑h*c)) := by
  have lim : Tendsto (step 1) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨stepZero 1,?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero one_ne_zero (by positivity : Real.sqrt n ≠ 0)
  apply (((hasDerivAt_iff_tendsto_slope_zero.mp der).comp lim).const_mul (h:ℂ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e : (n:ℝ) * step h n = h * (step 1 n)⁻¹ := by
    unfold step
    have p : (0:ℝ) < n := by positivity
    field_simp
    rw [Real.sq_sqrt p.le,mul_comm]
  have ec := congrArg Complex.ofReal e
  push_cast at ec
  simp only [Function.comp_apply,zero_add,zero,sub_zero,RCLike.real_smul_eq_coe_mul]
  rw [← mul_assoc,← mul_assoc,ec]
  exact congrArg (fun z : ℂ => (h:ℂ)*z*G (step 1 n)) (Complex.ofReal_inv (step 1 n))

theorem tiltPower (hs : Score μ s) (tf : Test f) (h u : ℝ)
    {v : ℂ} (base : Tendsto (fun n => transform μ f (fun _ => 1) u (step 1 n) ^ n)
      atTop (𝓝 v)) :
    Tendsto (fun n => transform μ f (tilt s (step h n)) u (step 1 n) ^ n)
      atTop (𝓝 (v * wave u (h*(∫ z, s z*f z ∂μ)))) := by
  let A := transform μ f (fun _ => 1) u
  let B := transform μ f s u
  have a0 : A 0 = 1 := by simp [A,transformZero]
  have b0 : B 0 = 0 := by simp [B,transformZero,hs.center]
  have al : Tendsto (fun n => A (step 1 n)) atTop (𝓝 1) := by
    have c : ContinuousAt A 0 := (transformDerivative (μ := μ) (testConst 1) tf u).continuousAt
    simpa only [a0] using! c.tendsto.comp (stepZero 1)
  have bl := scaledDerivative (transformDerivative hs.toTest tf u) b0 h
  let g := fun n => ↑(step h n) * B (step 1 n) / A (step 1 n)
  have gl : Tendsto (fun n : ℕ => (n:ℂ) * g n) atTop
      (𝓝 (↑(u*(h*(∫ z, s z*f z ∂μ))) * I)) := by
    have e : ↑(u*(h*(∫ z, s z*f z ∂μ))) * I =
        ((h:ℂ) * (↑(∫ z, s z*f z ∂μ) * (u:ℂ) * I))/1 := by push_cast; ring
    rw [e]
    simpa only [g,B,mul_div_assoc'] using! bl.div al one_ne_zero
  apply (base.mul (tendsto_one_add_pow_exp_of_tendsto gl)).congr'
  filter_upwards [al.eventually_ne one_ne_zero] with n hn
  rw [← mul_pow]
  congr 1
  have split : transform μ f (tilt s (step h n)) u (step 1 n) =
      A (step 1 n) + ↑(step h n) * B (step 1 n) := by
    unfold A B transform
    rw [← integral_const_mul, ← integral_add
      (waveWeighted (testConst 1) tf u (step 1 n)) ((waveWeighted hs.toTest tf u _).const_mul _)]
    apply integral_congr_ae
    filter_upwards with z
    unfold tilt
    push_cast
    ring
  rw [split]
  change A (step 1 n) * (1+g n) = _
  unfold g
  field_simp

end
end CausalEconometrics.Efficiency
