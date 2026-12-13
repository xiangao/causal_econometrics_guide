import ProfileInference.KMConsistency

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Set

theorem curveMeas (x : Rows) (n : ℕ) : Measurable (x.km n) := by
  unfold Rows.km survival Rows.grid
  simp_rw [prod_filter]
  exact Finset.measurable_prod _ fun t _ =>
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const

theorem bounded (x : Rows) (n : ℕ) (p : ∀ i < n, 0 ≤ x.w i) (t : ℝ) :
    x.km n t ∈ Icc (0:ℝ) 1 := by
  have h (u) : 1-x.d n u/x.r n u ∈ Icc (0:ℝ) 1 := by
    obtain ⟨a,b⟩ := x.valid n p u
    have le : x.d n u/x.r n u ≤ 1 := by
      by_cases k : 0 < x.r n u
      · exact (div_le_one k).mpr b
      have e : x.r n u = 0 := by linarith
      simp [e]
    exact ⟨sub_nonneg.mpr le,sub_le_self _ (div_nonneg a (a.trans b))⟩
  unfold Rows.km survival
  generalize x.grid n t = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact ⟨mul_nonneg (h a).1 ih.1,(mul_le_of_le_one_left ih.1 (h a).2).trans ih.2⟩

def area (τ : ℝ) (f : ℝ → ℝ) := ∫ t in Icc 0 τ, f t

theorem finiteArea (f : ℝ → ℝ) (m : Measurable f) (p : ∀ t, f t ∈ Icc (0:ℝ) 1)
    (τ : ℝ) : IntegrableOn f (Icc 0 τ) := by
  apply Integrable.of_bound m.aestronglyMeasurable 1
  filter_upwards with t
  rw [Real.norm_of_nonneg (p t).1]
  exact (p t).2

def target (T : Measure ℝ) (t : ℝ) := T.real (Ioi t)

theorem targetArea (T : Measure ℝ) [IsProbabilityMeasure T] (τ : ℝ) :
    IntegrableOn (target T) (Icc 0 τ) := by
  have h : Antitone (target T) := fun _ _ l => measureReal_mono (Ioi_subset_Ioi l)
  apply finiteArea _ h.measurable
  intro t
  exact ⟨measureReal_nonneg,by simp [target]⟩

theorem areaLimit {x : ℕ → Rows} {T : Measure ℝ} [IsProbabilityMeasure T] {τ : ℝ}
    (nonneg : ∀ n i, i < n → 0 ≤ (x n).w i) (pos : 0 ≤ τ) (h : Consistent x (F T) τ) :
    Tendsto (fun n => area τ ((x n).km n)) atTop (𝓝 (area τ (target T))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [h (ε/(τ+1)) (by positivity)] with n hn
  have b : ∀ t ∈ Icc 0 τ, ‖(x n).km n t - target T t‖ ≤ ε/(τ+1) := by
    intro t ht
    rw [Real.norm_eq_abs,target,← survivalAt]
    exact hn _ ht
  have i := finiteArea _ (curveMeas _ _) (bounded (x n) n (nonneg n)) τ
  have k := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun t => (x n).km n t - target T t)
    isCompact_Icc.measure_lt_top b
  rw [integral_sub i (targetArea T τ),Real.volume_real_Icc,sub_zero,max_eq_left pos] at k
  rw [dist_eq_norm]
  exact k.trans_lt (by rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; linarith)

end
end CausalEconometrics.KM
