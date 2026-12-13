import ProfileInference.KMModel

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Set

variable {C T : Measure ℝ} [IsProbabilityMeasure T] [IsProbabilityMeasure C] {τ : ℝ}

def reward (C : Measure ℝ) (τ : ℝ) (z : ℝ × ℝ) :=
  if z.1 ≤ z.2 then 1/follow C τ z.1 else 0

theorem followMeas (C : Measure ℝ) [IsProbabilityMeasure C] (τ : ℝ) :
    Measurable (follow C τ) := anti.measurable.comp (measurable_id.min measurable_const)

theorem followBound (C : Measure ℝ) [IsProbabilityMeasure C] (τ t : ℝ) :
    pre C τ ≤ follow C τ t := anti (min_le_right _ _)

theorem rewardMeas : Measurable (reward C τ) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_snd)
    (measurable_const.div ((followMeas C τ).comp measurable_fst)) measurable_const

theorem rewardBound (h : 0 < pre C τ) (z) :
    0 ≤ reward C τ z ∧ reward C τ z ≤ 1/pre C τ := by
  unfold reward
  have le := followBound C τ z.1
  split
  · exact ⟨div_nonneg zero_le_one (h.le.trans le),one_div_le_one_div_of_le h le⟩
  exact ⟨le_rfl,by positivity⟩

theorem rewardInt (h : 0 < pre C τ) : Integrable (reward C τ) (T.prod C) := by
  apply Integrable.of_bound rewardMeas.aestronglyMeasurable (1/pre C τ)
  filter_upwards with z
  rw [Real.norm_of_nonneg (rewardBound h z).1]
  exact (rewardBound h z).2

theorem censored (C : Measure ℝ) (τ t u v : ℝ) (b : Bool) :
    count (min u v) (reward C τ (u,v)) t b =
      (Ici u).indicator (fun _ => count u (1/follow C τ u) t b) v := by
  by_cases h : u ≤ v
  · rw [Set.indicator_of_mem h,min_eq_left h]
    simp [reward,h]
  rw [Set.indicator_of_notMem h]
  cases b <;> simp [reward,h,count]

theorem eventMoment (h : 0 < pre C τ) (t : ℝ) (ht : t ≤ τ) (b : Bool) :
    law (T.prod C) (fun z => min z.1 z.2) (reward C τ) t b = F T t b := by
  unfold F law
  rw [integral_prod _ (markInt (measurable_fst.min measurable_snd) (rewardInt h) _ _)]
  apply integral_congr_ae
  filter_upwards with u
  simp_rw [censored]
  rw [integral_indicator_const _ measurableSet_Ici,smul_eq_mul]
  change pre C u * count u (1/follow C τ u) t b = count u 1 t b
  by_cases k : u ≤ t
  · have p := h.trans_le (show pre C τ ≤ pre C u from anti (k.trans ht))
    rw [follow,min_eq_left (k.trans ht)]
    cases b <;> simp only [count,Bool.false_eq_true,↓reduceIte] <;>
      split_ifs <;> simp [p.ne']
  have l := lt_of_not_ge k
  cases b <;> simp [count,k,l.not_gt]

end
end CausalEconometrics.KM
