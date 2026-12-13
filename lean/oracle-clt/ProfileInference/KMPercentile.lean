import ProfileInference.KMConsistency
import ProfileInference.IPTWLogit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open ATT Influence IPTW

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} {U : ℕ → Ω → Z}
  {x : Z → ℝ} {q level : ℝ}

/-- A single probability-one event for all thresholds, including ties. -/
theorem frequencies (data : Sample μ P U) (m : Measurable x) (p : ∀ z, 0 ≤ x z) :
    ∀ᵐ ω ∂μ, ∀ t b, Tendsto (fun n =>
      empirical n (fun i => x (U i ω)) (fun _ => 1) t b)
      atTop (𝓝 (law P x (fun _ => 1) t b)) := by
  have all (k : ℕ) := uniformLaw data m measurable_const (integrable_const (1:ℝ))
    (fun _ => zero_le_one) k
  filter_upwards [ae_all_iff.mpr all] with ω h
  intro t b
  by_cases a : 0 ≤ t
  · obtain ⟨k,hk⟩ := exists_nat_gt t
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [h k _ (half_pos e)] with n hn
    rw [Real.dist_eq]
    exact (hn t ⟨a,hk.le⟩ b).trans_lt (half_lt_self e)
  have lt (z) : t < x z := (lt_of_not_ge a).trans_le (p z)
  cases b <;> simp [empirical,law,count,scoreMean,fun z => (lt z).not_ge,
    fun z => (lt z).not_gt]

/-- The fitted percentile can use the same sample as the curve. -/
theorem percentile (data : Sample μ P U) (m : Measurable x) (p : ∀ z, 0 ≤ x z)
    (lo : ∀ t < q, law P x (fun _ => 1) t false < level)
    (hi : ∀ t, q < t → level < law P x (fun _ => 1) t true)
    {y : ℕ → ℕ → Ω → ℝ} {u : ℕ → Ω → ℝ}
    (r : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, rank n (fun i => y n i ω) (u n ω) level)
    (fit : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      error n (fun i => x (U i ω)) (fun i => y n i ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 q) := by
  filter_upwards [frequencies data m p, r, fit] with ω h a b
  exact capLimit _ _ _ _ _ a b (fun t ht => ⟨_,lo t ht,h t false⟩)
    (fun t ht => ⟨_,hi t ht,h t true⟩)

end
end CausalEconometrics.KM
