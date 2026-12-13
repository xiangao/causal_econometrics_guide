import ProfileInference.LocalPower

/-! The oracle sum acquires exactly the mean shift given by the
derivative of the target along the local path. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}

def rootSum (U : ℕ → Ω → Z) (f : Z → ℝ) (n : ℕ) (ω : Ω) :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, f (U i ω)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem sumMeas (a : Sample P μ U) (tf : Test f) (n : ℕ) : Measurable (rootSum U f n) :=
  measurable_const.mul (Finset.measurable_fun_sum (Finset.range n) fun i _ => tf.meas.comp (a.meas i))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem waveProduct (a : Sample P μ U) (tf : Test f) {w : Z → ℝ}
    (mw : Measurable w) (u : ℝ) (n : ℕ) :
    (∫ ω, (↑(∏ i : Fin n, w (U i ω)) : ℂ) * wave u (rootSum U f n ω) ∂P) =
      transform μ f w u (step 1 n) ^ n := by
  let g := fun z => (w z : ℂ) * wave u (step 1 n*f z)
  have mg : Measurable g := mw.complex_ofReal.mul
    ((waveContinuous _).measurable.comp (measurable_const.mul tf.meas))
  have eq (ω) : (↑(∏ i : Fin n, w (U i ω)) : ℂ) * wave u (rootSum U f n ω) =
      ∏ i : Fin n, g (U i ω) := by
    unfold g
    rw [Finset.prod_mul_distrib,Complex.ofReal_prod]
    congr 1
    simp only [wave,rootSum,Finset.sum_range,step,one_div,Finset.mul_sum,Complex.ofReal_sum,
      Finset.sum_mul,Complex.exp_sum]
  simp_rw [eq]
  rw [iidProduct a n (g := fun _ => g) (fun _ => mg)]
  simp [g,transform]

theorem Test.lp (tf : Test f) : MemLp f 2 μ := by
  obtain ⟨M,_,b⟩ := tf.bound
  apply MemLp.of_bound tf.meas.aestronglyMeasurable M
  filter_upwards with z
  simpa using b z

theorem basePower (a : Sample P μ U) (hf : Score μ f) (u : ℝ) :
    Tendsto (fun n => transform μ f (fun _ => 1) u (step 1 n) ^ n) atTop
      (𝓝 (charFun (gaussianReal 0 (Var[f; μ]).toNNReal) u)) := by
  have law := ((a.law 0).identDistrib HasLaw.id).comp hf.meas
  have ind := a.ind.comp (fun _ => f) (fun _ => hf.meas)
  have ident (i) := ((a.law i).identDistrib (a.law 0)).comp hf.meas
  have moment : MemLp (f ∘ U 0) 2 P := law.memLp_iff.mpr hf.toTest.lp
  have var : Var[f ∘ U 0; P] = Var[f; μ] := law.variance_eq
  have mean : ∫ t, (f ∘ U 0) t ∂P = 0 := law.integral_eq.trans hf.center
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i => f ∘ U i)
    HasLaw.id moment ind ident
  rw [mean,var] at clt
  simp only [mul_zero,sub_zero,Function.comp_apply] at clt
  have l := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp clt.tendsto u
  change Tendsto (fun n => charFun (P.map (rootSum U f n)) u) atTop
    (𝓝 (charFun ((gaussianReal 0 (Var[f; μ]).toNNReal).map id) u)) at l
  rw [Measure.map_id] at l
  apply l.congr
  intro n
  rw [waveMap u (sumMeas a hf.toTest n)]
  simpa using waveProduct a hf.toTest (w := fun _ => 1) measurable_const u n

theorem localComplex (a : Sample P μ U) (hs : Score μ s) (h : ℝ) :
    ∀ᶠ n in atTop, ∀ g : Ω → ℂ,
      (∫ ω, g ω ∂localLaw P U s h n) =
        ∫ ω, (likelihood U s h n ω : ℂ) * g ω ∂P := by
  filter_upwards [(stepZero h).eventually hs.positive] with n hn
  intro g
  have nn (ω) : 0 ≤ likelihood U s h n ω :=
    (Finset.prod_pos (s := Finset.univ) (fun (i : Fin n) _ => hn (U i ω))).le
  have t := likelihoodTest a hs.toTest h n
  have pr : IsProbabilityMeasure
      (P.withDensity fun ω => ENNReal.ofReal (likelihood U s h n ω)) := by
    constructor
    rw [densityMass t nn, likelihoodMean a hs]
    simp
  unfold localLaw
  dsimp only
  rw [ite_eq_left pr,integral_withDensity_eq_integral_toReal_smul t.meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nn _),Complex.real_smul]

theorem oracleShift (a : Sample P μ U) (hs : Score μ s) (hf : Score μ f) (h u : ℝ) :
    Tendsto (fun n => ∫ ω, wave u (rootSum U f n ω) ∂localLaw P U s h n) atTop
      (𝓝 (charFun (gaussianReal 0 (Var[f; μ]).toNNReal) u *
        wave u (h*(∫ z, s z*f z ∂μ)))) := by
  apply (tiltPower hs hf.toTest h u (basePower a hf u)).congr'
  filter_upwards [localComplex a hs h] with n hn
  rw [hn]
  exact (waveProduct a hf.toTest (hs.tilted (step h n)).meas u n).symm

end
end CausalEconometrics.Efficiency
