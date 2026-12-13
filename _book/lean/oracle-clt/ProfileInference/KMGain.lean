import ProfileInference.KMSelection

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Set

variable (P : Measure ℝ) [IsProbabilityMeasure P]

theorem smoothAverage (a : Bool) (τ : ℝ) (w : ℝ → Bool → ℝ) (r : UnitRange w)
    (m : ∀ b, Measurable (fun x => w x b)) :
    ContinuousOn (fun t => avg P (fun x b => w x b * response a t x b)) (Icc 0 τ) := by
  have v (b : Bool) : ContinuousOn (fun t => ∫ x, w x b * response a t x b ∂P) (Icc 0 τ) := by
    refine continuousOn_of_dominated (F := fun t x => w x b * response a t x b)
      (fun t ht => ((m b).mul ((survivalOrder a ht.1).1.1 b).measurable).aestronglyMeasurable)
      ?_ (integrable_const (1:ℝ)) ?_
    · intro t ht
      filter_upwards with x
      have q := productUnit r (survivalOrder a ht.1).2 x b
      rw [Real.norm_of_nonneg q.1.le]
      exact q.2
    filter_upwards with x
    apply Continuous.continuousOn
    unfold response surv
    fun_prop (disch := norm_num)
  exact ((v false).add (v true)).div_const _

theorem integrated {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    area τ (contrast P c) ≤ area τ (gain P) := by
  have f (a) : ContinuousOn (fun t => avg P (response a t)) (Icc 0 τ) := by
    simpa using smoothAverage P a τ (fun _ _ => 1) (fun _ _ => ⟨one_pos,le_rfl⟩)
      (fun _ => measurable_const)
  have g (a) : ContinuousOn (fun t => meanUnder P (retention a c) (response a t))
      (Icc 0 τ) := by
    have m (b) : Measurable (fun x => retention a c x b) := by
      cases a
      · exact ((direction hc).2.1 b).measurable
      exact ((direction hc).1.1 b).measurable
    exact (smoothAverage P a τ _ (retentionRange a hc) m).div_const _
  exact setIntegral_mono_on ((g true).sub (g false)).integrableOn_Icc
    ((f true).sub (f false)).integrableOn_Icc measurableSet_Icc (fun _ ht => attenuated P hc ht.1)

end
end CausalEconometrics.KM
