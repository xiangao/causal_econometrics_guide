import ProfileInference.LocalOracle

/-! Transfer the linearization from the reference law to local laws.
A bounded continuous transform of an error converging in probability
allows the use of the likelihood second moment. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}

theorem weightedSmall (a : Sample P μ U) (hs : Score μ s) (h : ℝ)
    {W : ℕ → Ω → ℂ} (tw : ∀ n, Test (fun ω => ‖W n ω‖))
    (small : Tendsto (fun n => ∫ ω, ‖W n ω‖^2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, W n ω ∂localLaw P U s h n) atTop (𝓝 0) := by
  let C := Real.sqrt (Real.exp (h^2*Var[s; μ]))
  have lim : Tendsto (fun n => C * Real.sqrt (∫ ω, ‖W n ω‖^2 ∂P)) atTop (𝓝 0) := by
    simpa using small.sqrt.const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun n => norm_nonneg _) ?_
  filter_upwards [localComplex a hs h,eventually_gt_atTop 0] with n hn pn
  rw [hn]
  have tl := likelihoodTest a hs.toTest h n
  have lp : MemLp (likelihood U s h n) 2 P := tl.lp
  have wp : MemLp (fun ω => ‖W n ω‖) 2 P := (tw n).lp
  refine (norm_integral_le_of_norm_le (lp.norm.integrable_mul wp.norm) ?_).trans ?_
  · filter_upwards with ω
    simp
  have cs := integral_mul_norm_le_Lp_mul_Lq (f := likelihood U s h n)
    (g := fun ω => ‖W n ω‖) Real.HolderConjugate.two_two
    (by simpa using lp) (by simpa using wp)
  refine cs.trans ?_
  simp only [Real.norm_eq_abs,sq_abs,Real.rpow_two,abs_norm,← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (likelihoodBound a hs h pn))
    (Real.sqrt_nonneg _)

theorem waveGap (u x y : ℝ) :
    ‖wave u x-wave u y‖ = ‖wave u (x-y)-1‖ := by
  have e : wave u x-wave u y = wave u y * (wave u (x-y)-1) := by
    rw [mul_sub,← waveAdd,mul_one,add_sub_cancel]
  rw [e,norm_mul,waveNorm,one_mul]

variable {X Y : ℕ → Ω → ℝ}

theorem localTransfer (a : Sample P μ U) (hs : Score μ s) (h u : ℝ)
    (mx : ∀ n, Measurable (X n)) (my : ∀ n, Measurable (Y n))
    (err : TendstoInMeasure P (fun n ω => X n ω - Y n ω) atTop 0) :
    Tendsto (fun n => (∫ ω, wave u (X n ω) ∂localLaw P U s h n) -
      ∫ ω, wave u (Y n ω) ∂localLaw P U s h n) atTop (𝓝 0) := by
  let W := fun n ω => wave u (X n ω) - wave u (Y n ω)
  have mw (n) : Measurable (W n) :=
    ((waveContinuous u).measurable.comp (mx n)).sub ((waveContinuous u).measurable.comp (my n))
  have bound (n ω) : ‖W n ω‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [waveNorm,waveNorm]
    norm_num
  have tw (n) : Test (fun ω => ‖W n ω‖) :=
    ⟨(mw n).norm,2,by norm_num,fun ω => by simpa using bound n ω⟩
  simp_rw [← integral_sub (waveInt u (mx _)) (waveInt u (my _))]
  apply weightedSmall a hs h tw
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ms,_,ae⟩ := (err.comp hn).exists_seq_tendsto_ae
  refine ⟨ms,?_⟩
  have lim : Tendsto (fun j => ∫ ω, ‖W (ns (ms j)) ω‖^2 ∂P) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ)^2)
    · intro j; exact ((mw _).norm.pow_const _).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (bound _ _) 2
    filter_upwards [ae] with ω hω
    change Tendsto (fun j => X (ns (ms j)) ω - Y (ns (ms j)) ω) atTop (𝓝 0) at hω
    simp only [W,waveGap]
    have e : wave u 0 = 1 := by simp [wave]
    simpa only [e,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] using!
      (((waveContinuous u).continuousAt.tendsto.comp hω).sub_const 1).norm.pow 2
  simpa only [integral_zero] using lim

end
end CausalEconometrics.Efficiency
