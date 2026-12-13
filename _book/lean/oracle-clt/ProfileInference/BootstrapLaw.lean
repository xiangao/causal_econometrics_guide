import ProfileInference.Percentile
import ProfileInference.Rates

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}

/-- Weak consistency of the conditional law of one centered refit,
stated on continuity sets of the limiting distribution. -/
structure Consistent (P : Measure Ω) (Q : ℕ → Ω → Measure ℝ) (μ : Measure ℝ) : Prop where
  prob : ∀ n ω, IsProbabilityMeasure (Q n ω)
  meas : ∀ n D, MeasurableSet D → Measurable (fun ω => (Q n ω).real D)
  limit : ∀ D, MeasurableSet D → μ (frontier D) = 0 →
    TendstoInMeasure P (fun n ω => (Q n ω).real D) atTop (fun _ => μ.real D)

/-- Given the data, the B centered refits are independent draws from Q.
Only joint probabilities with events of the original pivot are needed. -/
def Resampling (P : Measure Ω) (Q : ℕ → Ω → Measure ℝ)
    (T : ℕ → Ω → ℝ) (Y : ℕ → Ω → Fin B → ℝ) :=
  ∀ n E, MeasurableSet E → ∀ D : Fin B → Set ℝ, (∀ i, MeasurableSet (D i)) →
    P.real {ω | T n ω ∈ E ∧ ∀ i, Y n ω i ∈ D i} =
      ∫ ω, (T n ⁻¹' E).indicator (fun _ => (1:ℝ)) ω * ∏ i, (Q n ω).real (D i) ∂P

variable {Q : ℕ → Ω → Measure ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Consistent.blocks (h : Consistent P Q μ) (D : Fin B → Set ℝ)
    (md : ∀ i, MeasurableSet (D i)) (null : ∀ i, μ (frontier (D i)) = 0)
    (A : ℕ → Set Ω) (ma : ∀ n, MeasurableSet (A n))
    {p : ℝ} (pivot : Tendsto (fun n => P.real (A n)) atTop (𝓝 p)) :
    Tendsto (fun n => ∫ ω, (A n).indicator (fun _ => (1:ℝ)) ω *
      ∏ i, (Q n ω).real (D i) ∂P) atTop (𝓝 (p * ∏ i, μ.real (D i))) := by
  let c := ∏ i, μ.real (D i)
  let v := fun n ω => ∏ i, (Q n ω).real (D i)
  let I := fun n => (A n).indicator (fun _ => (1:ℝ))
  have mi (n) : Measurable (I n) := measurable_const.indicator (ma n)
  have mv (n) : Measurable (v n) := Finset.measurable_fun_prod _ fun i _ => h.meas n _ (md i)
  have mag (M : Measure ℝ) [IsProbabilityMeasure M] : |∏ i, M.real (D i)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg (fun _ _ => measureReal_nonneg))]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => M.real (D i))
      (g := fun _ => (1:ℝ)) (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
  have iv (n) : Integrable (fun ω => I n ω * v n ω) P := by
    apply Integrable.of_bound ((mi n).mul (mv n)).aestronglyMeasurable 1
    filter_upwards with ω
    have := h.prob n ω
    by_cases e : ω ∈ A n
    · simpa only [Pi.mul_apply,I,v,e,Set.indicator_of_mem,one_mul,Real.norm_eq_abs] using mag (Q n ω)
    · simp [I,e]
  have small (i) : TendstoInMeasure P (fun n ω => (Q n ω).real (D i) - μ.real (D i))
      atTop 0 := by
    simpa only [tendstoInMeasure_iff_dist,Real.dist_eq,Pi.zero_apply,sub_zero]
      using h.limit (D i) (md i) (null i)
  have diff : Tendsto (fun n => ∫ ω, I n ω * v n ω - I n ω * c ∂P) atTop (𝓝 0) := by
    by_contra bad
    obtain ⟨U,hu,fr⟩ := not_tendsto_iff_exists_frequently_notMem.mp bad
    obtain ⟨ns,inc,fail⟩ := extraction_of_frequently_atTop fr
    obtain ⟨r,hr,lim⟩ := ProfileInference.simultaneous P _ small ns inc
    let k := ns ∘ r
    have conv : Tendsto (fun n => ∫ ω, I (k n) ω * v (k n) ω - I (k n) ω * c ∂P)
        atTop (𝓝 (∫ _ω, (0:ℝ) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => 2) _
        (integrable_const _) _ _
      · intro n
        exact (((mi _).mul (mv _)).sub ((mi _).mul measurable_const)).aestronglyMeasurable
      · intro n
        filter_upwards with ω
        have := h.prob (k n) ω
        by_cases e : ω ∈ A (k n)
        · simp only [Real.norm_eq_abs,I,Set.indicator_of_mem e,one_mul]
          exact (abs_sub _ _).trans (by unfold v c; linarith [mag μ,mag (Q (k n) ω)])
        · simp [I,e]
      · filter_upwards [lim] with ω hω
        have prod : Tendsto (fun n => v (k n) ω) atTop (𝓝 c) :=
          tendsto_finsetProd _ fun i _ => by
            simpa [k,Function.comp_def] using (hω i).add_const (μ.real (D i))
        have sub := prod.sub_const c
        rw [sub_self] at sub
        refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp sub)
        filter_upwards with n
        by_cases e : ω ∈ A (k n) <;> simp [I,e]
    rw [integral_zero] at conv
    obtain ⟨n,ok⟩ := (conv.eventually hu).exists
    exact fail (r n) ok
  have total := diff.add (pivot.mul_const c)
  rw [zero_add] at total
  apply total.congr
  intro n
  have ii : Integrable (I n) P := (integrable_const _).indicator (ma n)
  rw [integral_sub (iv n) (ii.mul_const c),integral_mul_const]
  have eq : ∫ ω, I n ω ∂P = P.real (A n) := integral_indicator_one (ma n)
  rw [eq,sub_add_cancel]

open Set Metric

theorem jointLimit {T : ℕ → Ω → ℝ} {Y : ℕ → Ω → Fin B → ℝ}
    (mt : ∀ n, Measurable (T n)) (my : ∀ n, Measurable (Y n))
    (pivot : TendstoInDistribution T atTop id (fun _ => P) μ)
    (h : Consistent P Q μ) (res : Resampling P Q T Y) :
    TendstoInDistribution (fun n ω => (T n ω,Y n ω)) atTop id (fun _ => P) (reference B μ) := by
  refine ⟨fun n => ((mt n).prodMk (my n)).aemeasurable, aemeasurable_id, ?_⟩
  let S : Set (Set (ℝ × (Fin B → ℝ))) := {s | ∃ E : Set ℝ, ∃ D : Fin B → Set ℝ,
    s = E ×ˢ univ.pi D ∧ MeasurableSet E ∧ μ (frontier E) = 0 ∧
      (∀ i, MeasurableSet (D i)) ∧ ∀ i, μ (frontier (D i)) = 0}
  have hs : IsPiSystem S := by
    rintro - ⟨E,D,rfl,me,ne,md,nd⟩ - ⟨F,G,rfl,mf,nf,mg,ng⟩ -
    refine ⟨E ∩ F,fun i => D i ∩ G i,?_,me.inter mf,null_frontier_inter ne nf,
      fun i => (md i).inter (mg i),fun i => null_frontier_inter (nd i) (ng i)⟩
    rw [prod_inter_prod,pi_inter_distrib]
  apply hs.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro - ⟨E,D,rfl,me,-,md,-⟩
    exact me.prod (MeasurableSet.univ_pi md)
  · intro u ou x xu
    obtain ⟨ε,ep,sub⟩ := Metric.isOpen_iff.mp ou x xu
    have radii (z : ℝ) : ∃ r ∈ Ioo 0 ε, μ (frontier (ball z r)) = 0 := by
      simpa only [thickening_singleton] using exists_null_frontier_thickening μ {z} ep
    choose r hr nr using radii
    refine ⟨ball x.1 (r x.1) ×ˢ univ.pi (fun i => ball (x.2 i) (r (x.2 i))),
      ⟨_,_,rfl,measurableSet_ball,nr _,fun _ => measurableSet_ball,fun _ => nr _⟩,?_,?_⟩
    · apply IsOpen.mem_nhds
      · exact isOpen_ball.prod (isOpen_set_pi finite_univ (by simp))
      · simp [fun z => (hr z).1]
    · apply Subset.trans _ sub
      rw [← ball_prod_same,ball_pi _ ep]
      exact prod_mono (ball_subset_ball (hr _).2.le)
        (pi_mono fun _ _ => ball_subset_ball (hr _).2.le)
  · rintro - ⟨E,D,rfl,me,ne,md,nd⟩
    have pv : Tendsto (fun n => P.real (T n ⁻¹' E)) atTop (𝓝 (μ.real E)) := by
      have boundary : (μ.map id) (frontier E) = 0 := by rwa [Measure.map_id]
      have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
        pivot.tendsto boundary
      change Tendsto _ _ (𝓝 ((μ.map id) E)) at lim
      rw [Measure.map_id] at lim
      apply ((ENNReal.tendsto_toReal (measure_ne_top μ E)).comp lim).congr
      intro n
      change ((P.map (T n)) E).toReal = _
      rw [Measure.map_apply (mt n) me,measureReal_def]
    apply NNReal.tendsto_coe.mp
    change Tendsto (fun n => (P.map (fun ω => (T n ω,Y n ω))).real (E ×ˢ univ.pi D))
      atTop (𝓝 (((reference B μ).map id).real (E ×ˢ univ.pi D)))
    have hd : (reference B μ).real (E ×ˢ univ.pi D) = μ.real E * ∏ i, μ.real (D i) := by
      simp only [reference,measureReal_def,Measure.prod_prod,Measure.pi_pi,
        ENNReal.toReal_mul,ENNReal.toReal_prod]
    rw [Measure.map_id,hd]
    apply (h.blocks D md nd _ (fun n => me.preimage (mt n)) pv).congr
    intro n
    rw [← res n E me D md,measureReal_def,measureReal_def,
      Measure.map_apply ((mt n).prodMk (my n)) (me.prod (MeasurableSet.univ_pi md))]
    congr 2
    ext ω
    simp

theorem BootstrapLaw.ofConditional {s : ℕ → ℝ} {θ : ℝ}
    {fit : ℕ → Ω → ℝ} {draw : ℕ → Ω → Fin B → ℝ}
    (mf : ∀ n, Measurable (fit n)) (md : ∀ n, Measurable (draw n))
    (pivot : TendstoInDistribution (fun n ω => s n * (θ - fit n ω)) atTop id (fun _ => P) μ)
    (h : Consistent P Q μ)
    (res : Resampling P Q (fun n ω => s n * (θ - fit n ω))
      (fun n ω i => s n * (draw n ω i - fit n ω))) :
    BootstrapLaw P μ s θ fit draw := by
  apply jointLimit _ _ pivot h res
  · exact fun n => measurable_const.mul (measurable_const.sub (mf n))
  · exact fun n => Measurable.of_eval fun i =>
      measurable_const.mul (((measurable_pi_apply i).comp (md n)).sub (mf n))

end
end CausalEconometrics.Bootstrap
