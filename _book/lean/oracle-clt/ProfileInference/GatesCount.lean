import ProfileInference.GatesNoise

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

def left (τ : Z → ℝ) (x : ℝ) (z : Z) : ℝ := if τ z ≤ x then 1 else 0

def cdf (μ : Measure Z) (τ : Z → ℝ) (x : ℝ) := ∫ z, left τ x z ∂μ

def share (U : ℕ → Ω → Z) (τ : Z → ℝ) (x : ℝ) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => left τ x (U i t))

variable {τ : Z → ℝ}

omit [IsProbabilityMeasure μ] in
theorem countBound (s : Sample P μ U) (mt : Measurable τ) (x : ℝ) (n : ℕ) (hn : 0 < n) :
    Integrable (fun t => (Real.sqrt n * (share U τ x n t - cdf μ τ x))^2) P ∧
    (∫ t, (Real.sqrt n * (share U τ x n t - cdf μ τ x))^2 ∂P) ≤ 1 := by
  let g i t := left τ x (U i t)
  have ml : Measurable (left τ x) :=
    Measurable.ite (measurableSet_le mt measurable_const) measurable_const measurable_const
  have unit (i : ℕ) (t) : |g i t| ≤ 1 := by unfold g left; split <;> norm_num
  have lp (i : ℕ) : MemLp (g i) 2 P :=
    MemLp.of_bound (ml.comp (s.meas i)).aestronglyMeasurable 1
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact unit i t)
  have mean (i) : ∫ t, g i t ∂P = cdf μ τ x := by
    unfold cdf
    rw [← (s.law i).map_eq,integral_map (s.meas i).aemeasurable ml.aestronglyMeasurable]
  let h i t := g i t - cdf μ τ x
  have mh := ml.sub (measurable_const (a := cdf μ τ x))
  have hp (i) : MemLp (h i) 2 P := (lp i).sub (memLp_const _)
  have zero (i) : ∫ t, h i t ∂P = 0 := by
    unfold h
    rw [integral_sub ((lp i).integrable (by norm_num)) (integrable_const _),mean]
    simp
  have off (i j) (_ : i < n) (_ : j < n) (ne : i ≠ j) :
      ∫ t, h i t * h j t ∂P = 0 := by
    have ind : IndepFun (h i) (h j) P := (s.ind.indepFun ne).comp mh mh
    change (∫ t, (h i * h j) t ∂P) = 0
    rw [ind.integral_mul_eq_mul_integral (hp i).aestronglyMeasurable
      (hp j).aestronglyMeasurable,zero,zero_mul]
  have diag (i) : (∫ t, (h i t)^2 ∂P) ≤ 1 := by
    have v := variance_eq_sub (lp i)
    rw [variance_eq_integral (lp i).aemeasurable,mean] at v
    unfold h
    rw [v]
    apply (sub_le_self _ (sq_nonneg _)).trans
    apply le_trans (b := ∫ _ : Ω, (1:ℝ) ∂P) _ (by simp)
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _)
    filter_upwards with t
    simpa only [Pi.pow_apply,sq_abs,one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (unit i t) 2
  have eq (t) : share U τ x n t - cdf μ τ x = scoreMean n (fun i => h i t) := by
    simp only [share,scoreMean,h,g,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
    field_simp
  simp_rw [eq]
  obtain ⟨int,e⟩ := orthogonalSum n h hp off
  refine ⟨int,?_⟩
  rw [e,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  exact (Finset.sum_le_sum (s := Finset.range n) (fun i _ => diag i)).trans (by simp)

omit [IsProbabilityMeasure μ] in
theorem countRare (s : Sample P μ U) (mt : Measurable τ) (x r : ℕ → ℝ)
    (rate : Tendsto (fun (n : ℕ) => Real.sqrt n * r n) atTop atTop) :
    Tendsto (fun n => P.real {t | r n ≤ |share U τ (x n) n t - cdf μ τ (x n)|})
      atTop (𝓝 0) := by
  have lim := rate.inv_tendsto_atTop.pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,rate.eventually (eventually_gt_atTop 0)] with n hn hr
  obtain ⟨int,le⟩ := countBound s mt (x n) n hn
  have mark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) int ((Real.sqrt n * r n)^2)
  rw [Pi.inv_apply,inv_pow,← one_div]
  apply le_trans _ ((le_div_iff₀' (pow_pos hr 2)).mpr (mark.trans le))
  refine measureReal_mono ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  have h := mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg (n:ℝ))
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ hr.le h 2

end
end CausalEconometrics.Gates
