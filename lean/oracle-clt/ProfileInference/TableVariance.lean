import ProfileInference.Transfer

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
open Influence
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I]
    [LocallyFiniteOrderBot I] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : I → ℝ} {U : ℕ → Ω → ℝ} {F V : (I → ℝ) → ℝ}

def deltaVariance (F : (I → ℝ) → ℝ) (p : I → ℝ) :=
  ∑ i, p i * (fderiv ℝ F p (Pi.single i 1 - p))^2

omit [LocallyFiniteOrderBot I] in
theorem deltaContinuous (df : ContDiffAt ℝ 1 F p) : ContinuousAt (deltaVariance F) p := by
  have dd := df.continuousAt_fderiv one_ne_zero
  let t (i : I) (q : I → ℝ) := q i * (fderiv ℝ F q (Pi.single i 1 - q))^2
  have term (i : I) : ContinuousAt (t i) p := by
    have disp : ContinuousAt (fun q => Pi.single i (1:ℝ) - q) p :=
      continuousAt_const.sub continuousAt_id
    have app : ContinuousAt (fun q => fderiv ℝ F q (Pi.single i 1 - q)) p := dd.clm_apply disp
    exact (continuous_apply i).continuousAt.mul (app.pow 2)
  have tsum := tendsto_finsetSum Finset.univ (fun i _ => (term i).tendsto)
  exact tsum

theorem UniformSeeds.deltaSpread (h : UniformSeeds P U) (hp : Weights p) (F : (I → ℝ) → ℝ) :
    spread P U (category p) (fderiv ℝ F p) = (deltaVariance F p).toNNReal := by
  let D := fderiv ℝ F p
  let X := fun ω => category p (U 0 ω)
  have meas : Measurable X := categoryMeas measurable_const (h.meas 0)
  have int : Integrable X P :=
    Integrable.of_bound meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => categoryBound _ _)
  have center : ∫ ω, X ω ∂P = p := h.center hp
  have mr : ∀ᵐ ω ∂P, U 0 ω ∈ Set.Ico (0:ℝ) 1 := by
    apply ae_of_ae_map (h.meas 0).aemeasurable
    rw [h.uniform]
    exact ae_restrict_mem measurableSet_Ico
  let b := fun i => (D (Pi.single i 1 - p))^2
  have eq : (fun ω => (D (X ω) - D p)^2) =ᵐ[P] (fun ω => ∑ i, X ω i * b i) := by
    filter_upwards [mr] with ω hw
    obtain ⟨i,hi⟩ := hp.single hw
    simp [X,hi,b,Pi.single_apply,ite_mul,map_sub]
  have coord (i) : Integrable (fun ω => X ω i) P :=
    (ContinuousLinearMap.proj (R := ℝ) i).integrable_comp int
  unfold spread
  apply congrArg Real.toNNReal
  change Var[fun ω => D (X ω); P] = _
  rw [variance_eq_integral (X := fun ω => D (X ω)) (D.continuous.measurable.comp meas).aemeasurable,
    D.integral_comp_comm int,center,integral_congr_ae eq,
    integral_finsetSum _ (fun i _ => (coord i).mul_const (b i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const,← eval_integral coord,center]

theorem UniformSeeds.samplingLimit (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (fitted U p F n ω - F p))
      atTop id (fun _ => P) (gaussianReal 0 (deltaVariance F p).toNNReal) := by
  obtain ⟨H,mH,eq,same⟩ := measurableVersion df
  have dh := (df.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq eq.symm
  rw [← h.deltaSpread hp]
  have lim := h.refitLimit hp mH dh (q := fun _ => p)
    (Eventually.of_forall fun _ => hp) tendsto_const_nhds
  apply lim.congr _ (EventuallyEq.rfl)
  intro n
  filter_upwards with ω
  rw [refit,same _ (tableRational _ _ _ _),eq.eq_of_nhds]
  rfl

/-- Bessel correction for the empirical mean of squared influence values. -/
def analyticSE (U : ℕ → Ω → ℝ) (p : I → ℝ) (V : (I → ℝ) → ℝ) (n : ℕ) (ω : Ω) :=
  Real.sqrt (V (table U p n ω) / (1 - 1/(n:ℝ))) / Real.sqrt n

theorem waldFromScale {T se : ℕ → Ω → ℝ} {θ : ℝ} (σ : NNReal) (sp : 0 < (σ : ℝ))
    (ms : ∀ n, Measurable (se n)) (zero : ∀ ω, se 0 ω = 0)
    (scale : TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * se n ω) atTop (fun _ => (σ:ℝ)))
    (normal : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (T n ω - θ))
      atTop id (fun _ => P) (gaussianReal 0 (σ^2))) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P T se θ σ z := by
  let err := fun (n : ℕ) ω => Real.sqrt n * (T n ω - θ)
  let inv := fun (n : ℕ) ω => (Real.sqrt n * se n ω)⁻¹
  have im (n) : AEMeasurable (inv n) P := (measurable_const.mul (ms n)).inv.aemeasurable
  have reciprocal : TendstoInMeasure P inv atTop (fun _ => (σ : ℝ)⁻¹) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (im n).aestronglyMeasurable)).2
    intro ns mono
    obtain ⟨sub,inc,ae⟩ := (scale.comp mono.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨sub,inc,?_⟩
    filter_upwards [ae] with ω hw
    exact hw.inv₀ sp.ne'
  have rem : TendstoInMeasure P (err - err) atTop 0 := by
    rw [sub_self]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have law := fittedATEStudentizedLimit P err err inv σ sp normal rem reciprocal
    normal.forall_aemeasurable im
  have student : TendstoInDistribution (fun n ω => (T n ω - θ) / se n ω)
      atTop id (fun _ => P) (gaussianReal 0 1) := by
    apply law.congr _ (EventuallyEq.rfl)
    intro n
    filter_upwards with ω
    by_cases hn : n = 0
    · simp [hn,err,inv,zero]
    have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n)).ne'
    dsimp only [err,inv]
    rw [← div_eq_mul_inv,mul_div_mul_left _ _ hs]
  exact ⟨scale,student,waldCoverageConsistentScale P _ _ _ z σ hz sp scale student⟩

/-- Studentization needs a consistent variance estimate and a sampling limit.
Both the estimate and its variance may depend on the sample size. -/
theorem waldOfLimit {T v : ℕ → Ω → ℝ} {θ : ℝ} (σ : NNReal) (sp : 0 < (σ : ℝ))
    (mv : ∀ n, Measurable (v n))
    (consistent : TendstoInMeasure P v atTop (fun _ => (σ : ℝ)^2))
    (normal : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (T n ω - θ))
      atTop id (fun _ => P) (gaussianReal 0 (σ^2))) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P T (fun n ω => Real.sqrt (v n ω / (1 - 1/(n:ℝ))) / Real.sqrt n) θ σ z := by
  let se := fun n ω => Real.sqrt (v n ω / (1 - 1/(n:ℝ))) / Real.sqrt n
  have scale := fittedSampleSEScale P v σ sp.le (fun n => (mv n).aemeasurable) consistent
  have ms (n) : Measurable (se n) := by unfold se; fun_prop
  exact waldFromScale σ sp ms (by simp [se]) scale normal z hz

theorem UniformSeeds.waldOfVariance (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) (vc : ContinuousAt V p) (agree : V p = deltaVariance F p)
    (pos : 0 < V p) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (fitted U p F) (analyticSE U p V) (F p) (Real.sqrt (V p)) z := by
  let σ : NNReal := ⟨Real.sqrt (V p),Real.sqrt_nonneg _⟩
  have sp : 0 < (σ : ℝ) := Real.sqrt_pos.mpr pos
  have sq : (σ : ℝ)^2 = V p := Real.sq_sqrt pos.le
  let v := fun n ω => V (table U p n ω)
  have mv (n) : Measurable (v n) := tableStatistic (h.tableMeas p n) (tableRational _ _ _) V
  have consistent : TendstoInMeasure P v atTop (fun _ => (σ:ℝ)^2) := by
    rw [sq]
    apply tendstoInMeasure_of_tendsto_ae (fun n => (mv n).aestronglyMeasurable)
    exact (h.law hp).mono fun _ hw => vc.tendsto.comp hw
  let err := fun (n : ℕ) ω => Real.sqrt n * (fitted U p F n ω - F p)
  have normal : TendstoInDistribution err atTop id (fun _ => P) (gaussianReal 0 (σ^2)) := by
    have lim := h.samplingLimit hp df
    rw [← agree,← sq,Real.toNNReal_pow sp.le,Real.toNNReal_coe] at lim
    exact lim
  exact waldOfLimit σ sp mv consistent normal z hz

theorem UniformSeeds.wald (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) (agree : V =ᶠ[𝓝 p] deltaVariance F)
    (pos : 0 < V p) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (fitted U p F) (analyticSE U p V) (F p) (Real.sqrt (V p)) z :=
  h.waldOfVariance hp df ((deltaContinuous df).congr agree.symm) agree.eq_of_nhds pos z hz

end
end CausalEconometrics.Bootstrap
