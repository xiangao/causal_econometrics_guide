import ProfileInference.TableVariance
import ProfileInference.NineNinetyNine

open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem subtractVanishing {X Y : ℕ → Ω → ℝ} {d : ℕ → ℝ}
    (mx : ∀ n, Measurable (X n)) (my : ∀ n, Measurable (Y n))
    (small : TendstoInMeasure P (fun n ω => X n ω - Y n ω + d n) atTop 0)
    (lim : Tendsto d atTop (𝓝 0)) : TendstoInMeasure P (X-Y) atTop 0 := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((mx n).sub (my n)).aestronglyMeasurable)).mpr
  intro k inc
  obtain ⟨l,hl,sub⟩ := (small.comp inc.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  filter_upwards [sub] with ω h
  simpa [Function.comp_def] using h.sub (lim.comp (inc.comp hl).tendsto_atTop)

variable {I : Type*} [Fintype I] [LinearOrder I] [LocallyFiniteOrderBot I]
    {p : I → ℝ} {U : ℕ → Ω → ℝ} {A V : ℕ → (I → ℝ) → ℝ} {F : (I → ℝ) → ℝ}

/-- The conditional law is centered on the numerical study estimate.
The size of the study error need only vanish in probability. -/
theorem Negligible.conditional (close : Negligible P U p (fun n q => A n q - F q))
    (sample : UniformSeeds P U) (hp : Weights p) (df : ContDiffAt ℝ 1 F p) :
    Consistent P (fun n => kernel P U p (A n) n)
      (gaussianReal 0 (deltaVariance F p).toNNReal) := by
  let Q := fun n ω => table U p n ω
  have m (n q) : Measurable (refit U (A n) n q) :=
    measurable_const.mul ((tableStatistic (sample.tableMeas q n) (tableRational U q n)
      (A n)).sub measurable_const)
  have meas (n) (D : Set ℝ) (md : MeasurableSet D) :
      Measurable (fun ω => (kernel P U p (A n) n ω).real D) := by
    have mt : Measurable (fun z : Ω × Ω => Q n z.1) := (sample.tableMeas p n).comp measurable_fst
    have ms : Measurable (fun z : Ω × Ω => table U (Q n z.1) n z.2) :=
      (Finset.measurable_fun_sum (Finset.range n) fun i _ =>
        categoryMeas mt ((sample.meas i).comp measurable_snd)).const_smul (n:ℝ)⁻¹
    have mr : Measurable (fun z : Ω × Ω => refit U (A n) n (Q n z.1) z.2) :=
      measurable_const.mul ((tableStatistic ms (fun _ => tableRational _ _ _ _) (A n)).sub
        (tableStatistic mt (fun _ => tableRational _ _ _ _) (A n)))
    simp only [kernel,measureReal_def,Measure.map_apply (m _ _) md]
    exact (measurable_measure_prodMk_left (ν := P) (mr md)).ennreal_toReal
  rw [← sample.deltaSpread hp]
  refine ⟨fun n ω => (Measure.isProbabilityMeasure_map_iff
    (m n (Q n ω)).aemeasurable).mpr inferInstance,meas,?_⟩
  intro D md null
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (meas n D md).aestronglyMeasurable)).mpr
  intro k inc
  have init := close (fun _ => p) (Eventually.of_forall fun _ => hp) tendsto_const_nhds
  obtain ⟨l,hl,sub⟩ := (init.comp inc.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  filter_upwards [sub,sample.valid hp,sample.law hp] with ω err hw lim
  let q := fun n => Q n ω
  let j := k ∘ l
  have top : Tendsto j atTop atTop := (inc.comp hl).tendsto_atTop
  obtain ⟨H,mH,eq,same⟩ := measurableVersion df
  have dh := (df.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq eq.symm
  let μ := gaussianReal 0 (spread P U (category p) (fderiv ℝ F p))
  let X := fun i => refit U (A (j i)) (j i) (q (j i))
  let Y := fun i => refit U H (j i) (q (j i))
  have base := sample.refitLimit hp mH dh hw lim
  have law : TendstoInDistribution Y atTop id (fun _ => P) μ :=
    ⟨fun i => base.forall_aemeasurable (j i),aemeasurable_id,base.tendsto.comp top⟩
  have result : TendstoInDistribution X atTop id (fun _ => P) μ := by
    apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ law _
      (fun i => (m _ _).aemeasurable)
    let d := fun i => root (j i) * (A (j i) (q (j i)) - F (q (j i)))
    have vanish : Tendsto d atTop (𝓝 0) := err
    refine subtractVanishing (fun i => m _ _) (fun i => sample.refitMeas mH _ _) ?_ vanish
    convert (close q hw lim).comp top using 1
    funext i u
    simp only [Y,d,refit,root,Function.comp_apply,same _ (tableRational _ _ _ _)]
    have sameQ : H (q (j i)) = F (q (j i)) := same _ (tableRational _ _ _ _)
    rw [sameQ]
    ring
  have bd : μ.map id (frontier D) = 0 := by rwa [Measure.map_id]
  have cv := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' result.tendsto bd
  change Tendsto _ _ (𝓝 (μ.map id D)) at cv
  rw [Measure.map_id] at cv
  exact (ENNReal.tendsto_toReal (measure_ne_top μ D)).comp cv

/-- In the initial study and in each resample, use the same numerical
procedure at sample size n. Variance estimates need only be consistent. -/
def NumericalInference (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ)
    (p : I → ℝ) (A V : ℕ → (I → ℝ) → ℝ) (θ v : ℝ) :=
  let law := gaussianReal 0 v.toNNReal
  let T := fun n => fitted U p (A n) n
  let se := fun n => analyticSE U p (V n) n
  TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (T n ω - θ)) atTop id (fun _ => P) law ∧
  Consistent P (fun n => kernel P U p (A n) n) law ∧
  Influence.WaldLimits P T se θ (Real.sqrt v) 1.96 ∧
  Intervals999 (repeated P 999) θ (draws 999 U p A) law

theorem Negligible.inference (close : Negligible P U p (fun n q => A n q - F q))
    (sample : UniformSeeds P U) (hp : Weights p) (df : ContDiffAt ℝ 1 F p)
    (consistent : TendstoInMeasure P (fun n ω => V n (table U p n ω)) atTop
      (fun _ => deltaVariance F p))
    (pos : 0 < deltaVariance F p) :
    NumericalInference P U p A V (F p) (deltaVariance F p) := by
  let T := fun n => fitted U p (A n) n
  have normal : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (T n ω - F p))
      atTop id (fun _ => P) (gaussianReal 0 (deltaVariance F p).toNNReal) := by
    apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (sample.samplingLimit hp df)
    · convert close (fun _ => p) (Eventually.of_forall fun _ => hp) tendsto_const_nhds using 1
      funext n ω
      simp only [T,fitted,root,Pi.sub_apply]
      ring
    · intro n
      exact (measurable_const.mul ((tableStatistic (sample.tableMeas p n)
        (tableRational _ _ _) (A n)).sub measurable_const)).aemeasurable
  have spread := sample.deltaSpread hp F
  have nz := ne_of_eq_of_ne spread (Real.toNNReal_pos.mpr pos).ne'
  have pct := close.intervals999 sample hp df nz
  rw [spread] at pct
  refine ⟨normal,close.conditional sample hp df,?_,pct⟩
  let σ : NNReal := ⟨Real.sqrt (deltaVariance F p),Real.sqrt_nonneg _⟩
  have sp : 0 < (σ : ℝ) := Real.sqrt_pos.mpr pos
  have sq : (σ : ℝ)^2 = deltaVariance F p := Real.sq_sqrt pos.le
  rw [← sq,Real.toNNReal_pow sp.le,Real.toNNReal_coe] at normal
  have mv (n) := tableStatistic (sample.tableMeas p n) (tableRational _ _ _) (V n)
  rw [← sq] at consistent
  exact waldOfLimit σ sp mv consistent normal _ (by norm_num)

end
end CausalEconometrics.Bootstrap
