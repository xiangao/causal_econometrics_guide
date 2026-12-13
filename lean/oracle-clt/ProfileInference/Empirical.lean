import ProfileInference.Delta

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ} {p : I → ℝ}

structure Weights (p : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

def start (p : I → ℝ) (i : I) := ∑ j ∈ Finset.Iio i, p j

/-- Divide [0,1) into adjacent intervals with the given probabilities.
The vector records which interval contains one random input. -/
def category (p : I → ℝ) (z : ℝ) (i : I) : ℝ :=
  if start p i ≤ z ∧ z < start p i + p i then 1 else 0

omit [Fintype I] in
theorem categoryMeas {q : Ω → I → ℝ} {z : Ω → ℝ} (mq : Measurable q) (mz : Measurable z) :
    Measurable (fun ω => category (q ω) (z ω)) := by
  refine Measurable.of_eval fun i => ?_
  have m (j : I) : Measurable (fun ω => q ω j) := (measurable_pi_apply j).comp mq
  have l : Measurable (fun ω => start (q ω) i) :=
    Finset.measurable_fun_sum _ fun j _ => m j
  exact Measurable.ite ((measurableSet_le l mz).inter (measurableSet_lt mz (l.add (m i))))
    measurable_const measurable_const

theorem categoryBound (p : I → ℝ) (z : ℝ) : ‖category p z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  unfold category
  split <;> simp

theorem Weights.interval (hp : Weights p) (i : I) :
    Ico (start p i) (start p i + p i) ⊆ Ico (0:ℝ) 1 := by
  apply Ico_subset_Ico (Finset.sum_nonneg fun j _ => hp.pos j)
  rw [start,Finset.sum_Iio_add_eq_sum_Iic,← hp.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hp.pos j)

theorem Weights.unique (hp : Weights p) {z : ℝ} {i j : I}
    (hi : z ∈ Ico (start p i) (start p i + p i))
    (hj : z ∈ Ico (start p j) (start p j + p j)) : i = j := by
  have le {a b : I} (lt : a < b) : start p a + p a ≤ start p b := by
    rw [start,Finset.sum_Iio_add_eq_sum_Iic]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) lt))
      (fun k _ _ => hp.pos k)
  exact le_antisymm (le_of_not_gt fun h => hj.2.not_ge ((le h).trans hi.1))
    (le_of_not_gt fun h => hi.2.not_ge ((le h).trans hj.1))

theorem Weights.single (hp : Weights p) {z : ℝ} (hz : z ∈ Ico (0:ℝ) 1) :
    ∃ i, category p z = Pi.single i 1 := by
  have ne : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    have := hp.total
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at this
    exact zero_ne_one this
  let A := Finset.univ.filter fun i => z < start p i + p i
  have nonempty : A.Nonempty := by
    let m := Finset.univ.max' ne
    have eq : Finset.Iic m = Finset.univ :=
      Finset.eq_univ_of_forall fun j => Finset.mem_Iic.mpr (Finset.le_max' _ j (Finset.mem_univ _))
    refine ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    rw [start,Finset.sum_Iio_add_eq_sum_Iic,eq,hp.total]
    exact hz.2
  let i := A.min' nonempty
  have hi : z ∈ Ico (start p i) (start p i + p i) := by
    refine ⟨?_,(Finset.mem_filter.mp (A.min'_mem nonempty)).2⟩
    by_cases h : (Finset.Iio i).Nonempty
    · let j := (Finset.Iio i).max' h
      have lt : j < i := Finset.mem_Iio.mp (Finset.max'_mem _ h)
      have eq : Finset.Iic j = Finset.Iio i := by
        ext k
        exact ⟨fun hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt lt),
          fun hk => Finset.mem_Iic.mpr (Finset.le_max' _ _ hk)⟩
      by_contra! bad
      apply lt.not_ge
      apply A.min'_le
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rwa [start,Finset.sum_Iio_add_eq_sum_Iic,eq]
    · rw [start,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty]
      exact hz.1
  refine ⟨i,?_⟩
  funext j
  by_cases eq : j = i
  · subst j
    simp [category,hi.1,hi.2]
  · have out : ¬ (start p j ≤ z ∧ z < start p j + p j) := fun hj => eq (hp.unique hj hi)
    simp [category,ite_eq_right out,Pi.single_eq_of_ne eq]

structure UniformSeeds (P : Measure Ω) (U : ℕ → Ω → ℝ) : Prop extends Seeds P U where
  uniform : P.map (U 0) = volume.restrict (Ico (0:ℝ) 1)

omit [IsProbabilityMeasure P] in
theorem UniformSeeds.prob (h : UniformSeeds P U) (hp : Weights p) (i : I) :
    P.real {ω | category p (U 0 ω) i = 1} = p i := by
  have eq : {ω | category p (U 0 ω) i = 1} = U 0 ⁻¹' Ico (start p i) (start p i+p i) := by
    ext ω
    simp [category,Set.mem_Ico]
  rw [measureReal_def,eq,← Measure.map_apply (h.meas 0) measurableSet_Ico,h.uniform,
    Measure.restrict_apply measurableSet_Ico,inter_eq_self_of_subset_left (hp.interval i),
    Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal (hp.pos i)]

theorem UniformSeeds.center (h : UniformSeeds P U) (hp : Weights p) :
    target P U (category p) = p := by
  have m (i : I) : Measurable (fun ω => category p (U 0 ω) i) :=
    (measurable_pi_apply i).comp (categoryMeas measurable_const (h.meas 0))
  have int (i : I) : Integrable (fun ω => category p (U 0 ω) i) P := by
    apply Integrable.of_bound (m i).aestronglyMeasurable 1
    filter_upwards with ω
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mp (categoryBound p (U 0 ω)) i
  funext i
  rw [target,eval_integral int]
  have eq (ω) : category p (U 0 ω) i = {ω | category p (U 0 ω) i = 1}.indicator
      (1 : Ω → ℝ) ω := by
    by_cases hh : start p i ≤ U 0 ω ∧ U 0 ω < start p i + p i
    · rw [indicator_of_mem (show ω ∈ {ω | category p (U 0 ω) i = 1} from ite_eq_left hh)]
      exact ite_eq_left hh
    · rw [indicator_of_notMem (show ω ∉ {ω | category p (U 0 ω) i = 1} by simp [category,hh])]
      exact ite_eq_right hh
  exact (integral_congr_ae (Eventually.of_forall eq)).trans
    ((integral_indicator_one (measurableSet_eq_fun (m i) measurable_const)).trans (h.prob hp i))

def table (U : ℕ → Ω → ℝ) (p : I → ℝ) (n : ℕ) := mean U (category p) n

omit [IsProbabilityMeasure P] in
theorem UniformSeeds.paired (h : UniformSeeds P U) {q : ℕ → I → ℝ}
    (lim : Tendsto q atTop (𝓝 p)) : Paired P U (fun n => category (q n)) (category p) := by
  refine ⟨h.toSeeds,fun _ => categoryMeas measurable_const measurable_id,
    categoryMeas measurable_const measurable_id,⟨1,fun _ => ⟨categoryBound _ _,fun _ =>
      categoryBound _ _⟩⟩,?_⟩
  have nt (x : ℝ) : ∀ᵐ ω ∂P, U 0 ω ≠ x := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    change P (U 0 ⁻¹' {x}) = 0
    rw [← Measure.map_apply (h.meas 0) (measurableSet_singleton _),h.uniform,measure_singleton]
  have all := ae_all_iff.mpr (fun i : I => (nt (start p i)).and (nt (start p i+p i)))
  filter_upwards [all] with ω hw
  apply tendsto_pi_nhds.mpr
  intro i
  have a : Tendsto (fun n => start (q n) i) atTop (𝓝 (start p i)) :=
    tendsto_finsetSum _ fun j _ => tendsto_pi_nhds.mp lim j
  have b := a.add (tendsto_pi_nhds.mp lim i)
  apply Filter.EventuallyEq.tendsto
  rcases (hw i).1.lt_or_gt with lo|lo
  · filter_upwards [a.eventually_const_lt lo] with n hn
    simp [category,lo.not_ge,hn.not_ge]
  rcases (hw i).2.lt_or_gt with hi|hi
  · filter_upwards [a.eventually_lt_const lo,b.eventually_const_lt hi] with n l r
    simp [category,l.le,r,lo.le,hi]
  · filter_upwards [b.eventually_lt_const hi] with n hn
    simp [category,hi.not_gt,hn.not_gt]

omit [IsProbabilityMeasure P] in
theorem UniformSeeds.valid (h : UniformSeeds P U) (hp : Weights p) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Weights (table U p n ω) := by
  have inRange (i) : ∀ᵐ ω ∂P, U i ω ∈ Ico (0:ℝ) 1 := by
    have ae : ∀ᵐ z ∂P.map (U i), z ∈ Ico (0:ℝ) 1 := by
      rw [(h.ident i).map_eq,h.uniform]
      exact ae_restrict_mem measurableSet_Ico
    exact ae_of_ae_map (h.meas i).aemeasurable ae
  filter_upwards [ae_all_iff.mpr inRange] with ω hw
  filter_upwards [eventually_gt_atTop 0] with n hn
  constructor
  · intro j
    simp only [table,mean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    unfold category
    split <;> norm_num
  · have each (i) : ∑ j, category p (U i ω) j = 1 := by
      obtain ⟨j,eq⟩ := hp.single (hw i)
      simp [eq,Pi.single_apply]
    simp only [table,mean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [each,hn.ne']

theorem UniformSeeds.law (h : UniformSeeds P U) (hp : Weights p) :
    ∀ᵐ ω ∂P, Tendsto (fun n => table U p n ω) atTop (𝓝 p) := by
  have all (j : I) : ∀ᵐ ω ∂P, Tendsto (fun n => table U p n ω j) atTop (𝓝 (p j)) := by
    let f := fun z => category p z j
    have mf : Measurable f := (measurable_pi_apply j).comp (categoryMeas (measurable_const (a := p)) measurable_id)
    have int : Integrable (f ∘ U 0) P := Integrable.of_bound
      (mf.comp (h.meas 0)).aestronglyMeasurable 1 (Eventually.of_forall fun ω =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mp (categoryBound p (U 0 ω)) j)
    have ll := strong_law_ae_real (fun i => f ∘ U i) int
      (fun _ _ hij => (h.indep.indepFun hij).comp mf mf) (fun i => (h.ident i).comp mf)
    have eq : ∫ ω, (f ∘ U 0) ω ∂P = p j := by
      have hv : Integrable (fun ω => category p (U 0 ω)) P :=
        Integrable.of_bound (categoryMeas measurable_const (h.meas 0)).aestronglyMeasurable
          1 (Eventually.of_forall fun _ => categoryBound _ _)
      exact ((ContinuousLinearMap.proj j : (I → ℝ) →L[ℝ] ℝ).integral_comp_comm hv).trans
        (congrFun (h.center hp) j)
    rw [eq] at ll
    simpa only [table,mean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,f,Function.comp_apply,
      div_eq_inv_mul] using ll
  filter_upwards [ae_all_iff.mpr all] with ω hw
  exact tendsto_pi_nhds.mpr hw

end
end CausalEconometrics.Bootstrap
