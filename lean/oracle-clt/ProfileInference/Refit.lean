import ProfileInference.Empirical

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {p : I → ℝ}
    {F : (I → ℝ) → ℝ} {D : (I → ℝ) →L[ℝ] ℝ}

def refit (U : ℕ → Ω → ℝ) (F : (I → ℝ) → ℝ) (n : ℕ) (q : I → ℝ) (ω : Ω) :=
  Real.sqrt n * (F (table U q n ω) - F q)

/-- Distribution of one centered refit, conditional on the table. -/
def kernel (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : I → ℝ) (F : (I → ℝ) → ℝ) (n : ℕ) (ω : Ω) :=
  P.map (refit U F n (table U p n ω))

omit [Fintype I] [IsProbabilityMeasure P] in
theorem UniformSeeds.tableMeas (h : UniformSeeds P U) (p : I → ℝ) (n : ℕ) :
    Measurable (table U p n) :=
  h.toSeeds.meanMeas (categoryMeas measurable_const measurable_id) n

omit [Fintype I] [IsProbabilityMeasure P] in
theorem UniformSeeds.refitMeas (h : UniformSeeds P U) (mf : Measurable F) (n : ℕ) (q : I → ℝ) :
    Measurable (refit U F n q) :=
  measurable_const.mul ((mf.comp (h.tableMeas q n)).sub measurable_const)

omit [Fintype I] in
theorem UniformSeeds.kernelMeas (h : UniformSeeds P U) (p : I → ℝ) (mf : Measurable F)
    (n : ℕ) {A : Set ℝ} (ma : MeasurableSet A) :
    Measurable (fun ω => (kernel P U p F n ω).real A) := by
  have mt : Measurable (fun z : Ω × Ω => table U p n z.1) := (h.tableMeas p n).comp measurable_fst
  have ms : Measurable (fun z : Ω × Ω => table U (table U p n z.1) n z.2) :=
    (Finset.measurable_fun_sum (Finset.range n) fun i _ =>
      categoryMeas mt ((h.meas i).comp measurable_snd)).const_smul (n:ℝ)⁻¹
  have m : Measurable (fun z : Ω × Ω => refit U F n (table U p n z.1) z.2) :=
    measurable_const.mul ((mf.comp ms).sub (mf.comp mt))
  simp only [kernel,measureReal_def,Measure.map_apply (h.refitMeas mf _ _) ma]
  exact (measurable_measure_prodMk_left (ν := P) (m ma)).ennreal_toReal

/-- Deterministic sequence of sampling distributions tending to p.
The sample size and the sampling distribution may change together. -/
theorem UniformSeeds.refitLimit (h : UniformSeeds P U) (hp : Weights p)
    (mf : Measurable F) (df : HasStrictFDerivAt F D p)
    {q : ℕ → I → ℝ} (hq : ∀ᶠ n in atTop, Weights (q n)) (lim : Tendsto q atTop (𝓝 p)) :
    TendstoInDistribution (fun n => refit U F n (q n)) atTop id (fun _ => P)
      (gaussianReal 0 (spread P U (category p) D)) := by
  have df' : HasStrictFDerivAt F D (target P U (category p)) := by rwa [h.center hp]
  have base := (h.paired lim).delta mf df'
  refine ⟨fun n => (h.refitMeas mf n _).aemeasurable,aemeasurable_id,?_⟩
  apply base.tendsto.congr'
  filter_upwards [hq] with n hn
  apply Subtype.ext
  change P.map (centered P U (fun m => category (q m)) F n) = P.map (refit U F n (q n))
  congr 1
  funext ω
  rw [centered,h.center hn]
  rfl

/-- Almost sure weak convergence of the conditional error distribution
on the continuity sets of its Gaussian limit. -/
theorem UniformSeeds.kernelLimit (h : UniformSeeds P U) (hp : Weights p)
    (mf : Measurable F) (df : HasStrictFDerivAt F D p) :
    ∀ᵐ ω ∂P, ∀ A : Set ℝ, gaussianReal 0 (spread P U (category p) D) (frontier A) = 0 →
      Tendsto (fun n => (kernel P U p F n ω).real A) atTop
        (𝓝 ((gaussianReal 0 (spread P U (category p) D)).real A)) := by
  filter_upwards [h.valid hp,h.law hp] with ω hw lim
  intro A null
  let μ := gaussianReal 0 (spread P U (category p) D)
  have bd : μ.map id (frontier A) = 0 := by rwa [Measure.map_id]
  have law := h.refitLimit hp mf df hw lim
  have cv := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' law.tendsto bd
  change Tendsto _ _ (𝓝 (μ.map id A)) at cv
  rw [Measure.map_id] at cv
  exact (ENNReal.tendsto_toReal (measure_ne_top μ A)).comp cv

theorem UniformSeeds.consistent (h : UniformSeeds P U) (hp : Weights p)
    (mf : Measurable F) (df : HasStrictFDerivAt F D p) :
    Consistent P (kernel P U p F) (gaussianReal 0 (spread P U (category p) D)) where
  prob n ω := (Measure.isProbabilityMeasure_map_iff (h.refitMeas mf n (table U p n ω)).aemeasurable).mpr inferInstance
  meas n _ ma := h.kernelMeas p mf n ma
  limit A ma null := tendstoInMeasure_of_tendsto_ae
    (fun n => (h.kernelMeas p mf n ma).aestronglyMeasurable)
    ((h.kernelLimit hp mf df).mono fun _ hw => hw A null)

def fitted (U : ℕ → Ω → ℝ) (p : I → ℝ) (F : (I → ℝ) → ℝ) (n : ℕ) (ω : Ω) :=
  F (table U p n ω)

def root (n : ℕ) := Real.sqrt n

theorem UniformSeeds.pivot (h : UniformSeeds P U) (hp : Weights p)
    (mf : Measurable F) (df : HasStrictFDerivAt F D p) :
    TendstoInDistribution (fun n ω => root n * (F p - fitted U p F n ω))
      atTop id (fun _ => P) (gaussianReal 0 (spread P U (category p) D)) := by
  have law := h.refitLimit hp mf.neg df.neg (Eventually.of_forall fun _ => hp) tendsto_const_nhds
  have eq : spread P U (category p) (-D) = spread P U (category p) D := by
    unfold spread
    exact congrArg Real.toNNReal (variance_neg (μ := P) (X := fun ω => D (category p (U 0 ω))))
  rw [eq] at law
  apply law.congr _ (EventuallyEq.rfl)
  intro n
  filter_upwards with ω
  simp only [refit,Pi.neg_apply,neg_sub_neg,root,fitted]

/-- The sampling design identity specifies independent refits conditional
on the observed table. Both distributional limits follow from smoothness. -/
theorem UniformSeeds.bootstrap {B : ℕ} (h : UniformSeeds P U) (hp : Weights p)
    (mf : Measurable F) (df : HasStrictFDerivAt F D p)
    {draw : ℕ → Ω → Fin B → ℝ} (md : ∀ n, Measurable (draw n))
    (res : Resampling P (kernel P U p F) (fun n ω => root n * (F p - fitted U p F n ω))
      (fun n ω i => root n * (draw n ω i - fitted U p F n ω))) :
    BootstrapLaw P (gaussianReal 0 (spread P U (category p) D)) root (F p) (fitted U p F) draw :=
  BootstrapLaw.ofConditional (fun n => mf.comp (h.tableMeas p n)) md (h.pivot hp mf df)
    (h.consistent hp mf df) res

end
end CausalEconometrics.Bootstrap
