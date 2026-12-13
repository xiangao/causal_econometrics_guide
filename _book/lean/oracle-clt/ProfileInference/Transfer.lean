import ProfileInference.Tables

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- On empirical frequency tables, any deterministic algorithm defines
a measurable statistic, even with arbitrary defaults for failed fits. -/
theorem tableStatistic {t : Ω → I → ℝ} (mt : Measurable t)
    (ht : ∀ ω, t ω ∈ rationalRows I) (F : (I → ℝ) → ℝ) : Measurable (fun ω => F (t ω)) := by
  intro S _
  have eq : (fun ω => F (t ω)) ⁻¹' S = t ⁻¹' (rationalRows I ∩ F ⁻¹' S) := by
    ext ω
    simp [ht ω]
  rw [eq]
  exact mt ((show (rationalRows I).Countable from countable_range _).mono
    inter_subset_left).measurableSet

variable [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {p : I → ℝ}
    {F G : (I → ℝ) → ℝ} {A C : ℕ → (I → ℝ) → ℝ}

def Negligible (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : I → ℝ) (A : ℕ → (I → ℝ) → ℝ) :=
  ∀ q : ℕ → I → ℝ, (∀ᶠ n in atTop, Weights (q n)) → Tendsto q atTop (𝓝 p) →
    TendstoInMeasure P (fun n ω => root n * A n (table U (q n) n ω)) atTop 0

omit [IsProbabilityMeasure P] in
theorem Negligible.neg (h : Negligible P U p (fun n t => A n t - F t)) :
    Negligible P U p (fun n t => -A n t - (-F) t) := by
  intro q hw lim
  have m := h q hw lim
  rw [tendstoInMeasure_iff_norm] at m ⊢
  intro ε hε
  apply (m ε hε).congr
  intro n
  simp only [Pi.neg_apply,neg_sub_neg,Pi.zero_apply,sub_zero,norm_mul,Real.norm_eq_abs,abs_sub_comm]

/-- A tolerance vanishing at the root-n scale in probability suffices
if every convergent numerical sequence obeys the deterministic bound. -/
theorem Negligible.transfer {ε : ℕ → (I → ℝ) → ℝ}
    (small : Negligible P U p ε) (h : UniformSeeds P U) (hp : Weights p)
    (rate : ∀ (k : ℕ → ℕ) (t : ℕ → I → ℝ), StrictMono k → Tendsto t atTop (𝓝 p) →
      Tendsto (fun i => root (k i) * ε (k i) (t i)) atTop (𝓝 0) →
      Tendsto (fun i => root (k i) * A (k i) (t i)) atTop (𝓝 0)) :
    Negligible P U p A := by
  intro q hw lim
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (measurable_const.mul (tableStatistic (h.tableMeas (q n) n)
      (tableRational U (q n) n) (A n))).aestronglyMeasurable)).mpr
  intro ns inc
  have mt := (h.paired lim).meanLimit
  rw [h.center hp] at mt
  obtain ⟨r,hr,rows⟩ := (mt.comp inc.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨s,hs,err⟩ := ((small q hw lim).comp (inc.comp hr).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r ∘ s,hr.comp hs,?_⟩
  filter_upwards [rows,err] with ω hq he
  exact rate (ns ∘ r ∘ s) (fun i => table U (q (ns (r (s i)))) (ns (r (s i))) ω)
    (inc.comp (hr.comp hs)) (hq.comp hs.tendsto_atTop) he

def draws (B : ℕ) (U : ℕ → Ω → ℝ) (p : I → ℝ) (A : ℕ → (I → ℝ) → ℝ)
    (n : ℕ) := samples B U p (A n) n

theorem Negligible.experiment (close : Negligible P U p (fun n t => A n t - F t))
    (h : UniformSeeds P U) (hp : Weights p) (df : ContDiffAt ℝ 1 F p) (B : ℕ) :
    BootstrapLaw (repeated P B) (gaussianReal 0 (spread P U (category p) (fderiv ℝ F p)))
      root (F p) (fun n z => fitted U p F n z.1) (draws B U p A) := by
  let T := fun n ω => root n * (F p - F (table U p n ω))
  let R := fun n ω w => root n * (A n (table U (table U p n ω) n w) - F (table U p n ω))
  have mt (n) : Measurable (T n) := measurable_const.mul (measurable_const.sub
    (tableStatistic (h.tableMeas p n) (tableRational U p n) F))
  have mr (n) : Measurable (Function.uncurry (R n)) := by
    have m : Measurable (fun z : Ω × Ω => table U p n z.1) := (h.tableMeas p n).comp measurable_fst
    have ms : Measurable (fun z : Ω × Ω => table U (table U p n z.1) n z.2) :=
      (Finset.measurable_fun_sum (Finset.range n) fun i _ =>
        categoryMeas m ((h.meas i).comp measurable_snd)).const_smul (n:ℝ)⁻¹
    exact measurable_const.mul ((tableStatistic ms (fun _ => tableRational _ _ _ _) (A n)).sub
      (tableStatistic m (fun _ => tableRational _ _ _ _) F))
  obtain ⟨H,mH,eq,same⟩ := measurableVersion df
  have dh := (df.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq eq.symm
  apply repeatedLimit B mt mr
  · have pivot := h.pivot hp mH dh
    have ident : (fun n ω => root n * (H p - fitted U p H n ω)) = T := by
      funext n ω
      rw [fitted,same _ (tableRational _ _ _ _),eq.eq_of_nhds]
    rwa [ident] at pivot
  filter_upwards [h.valid hp,h.law hp] with ω hw lim
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.refitLimit hp mH dh hw lim)
  · convert close (fun n => table U p n ω) hw lim using 1
    funext n w
    simp only [Pi.sub_apply,R,root,refit,same _ (tableRational _ _ _ _)]
    ring
  · exact fun n => ((mr n).comp (measurable_const.prodMk measurable_id)).aemeasurable

def NumericalGuarantees (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : I → ℝ) (l u : ℝ)
    (A C : ℕ → (I → ℝ) → ℝ) :=
  let lower := draws 1000 U p A
  let upper := draws 1000 U p C
  let cov := coverage (repeated P 1000) l u
  AtLeast (949/1001) (fun n => cov (fun ω => type7 (1/40) (lower n ω))
    (fun ω => type7 (39/40) (upper n ω))) ∧
  AtLeast (951/1001) (fun n => cov (fun ω => order 24 (lower n ω))
    (fun ω => order 975 (upper n ω)))

theorem transferCoverage (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) (dg : ContDiffAt ℝ 1 G p)
    (left : Negligible P U p (fun n t => A n t - F t))
    (right : Negligible P U p (fun n t => C n t - G t))
    (vf : spread P U (category p) (fderiv ℝ F p) ≠ 0)
    (vg : spread P U (category p) (fderiv ℝ G p) ≠ 0) :
    NumericalGuarantees P U p (F p) (G p) A C := by
  have lo := left.experiment h hp df 1000
  have hi := right.neg.experiment h hp dg.neg 1000
  have eq : spread P U (category p) (fderiv ℝ (-G) p) =
      spread P U (category p) (fderiv ℝ G p) := by
    rw [fderiv_neg]
    exact congrArg Real.toNNReal (variance_neg (μ := P)
      (X := fun ω => fderiv ℝ G p (category p (U 0 ω))))
  rw [eq] at hi
  have rr : BootstrapLaw (repeated P 1000)
      (gaussianReal 0 (spread P U (category p) (fderiv ℝ G p)))
      root (-(G p)) (-(fun n z => fitted U p G n z.1)) (-(draws 1000 U p C)) := hi
  have pos : ∀ᶠ n in atTop, 0 < root n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold root
    positivity
  have := nullSingletonClass_gaussianReal (μ := 0) vf
  have := nullSingletonClass_gaussianReal (μ := 0) vg
  exact ⟨chapterCoverage lo rr pos pos,outwardCoverage lo rr pos pos⟩

end
end CausalEconometrics.Bootstrap
