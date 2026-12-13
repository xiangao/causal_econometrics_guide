import ProfileInference.LTMLETail
import ProfileInference.BLPGram

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open ATT Influence

theorem hitMean {δ : ℝ} (h : 0 < δ) : 0 < ∫ z, hit δ z ∂population := by
  rw [hit,integral_indicator (tailOpen δ).measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  exact ENNReal.toReal_pos (tailPositive h).ne' (measure_ne_top _ _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Record} {f : Predictions Ω}

/-- Even a data-dependent fit cannot satisfy the unbounded oracle
noise condition with a fixed positive lower bound at the first visit.
No claim about a different limit or failure of coverage follows. -/
theorem floorObstruction (data : Sample P population U) {δ : ℝ} (h : 0 < δ)
    (bound : ∀ n i ω, i < n → δ ≤ (f n i ω).p) : ¬ Rates U P true f := by
  intro fit
  have m : Measurable (hit δ) := measurable_const.indicator (tailOpen δ).measurableSet
  have j : Integrable (hit δ) population :=
    (integrable_const _).indicator (tailOpen δ).measurableSet
  have law := BLP.Model.strong data m j
  obtain ⟨k,hk,sub⟩ := fit.noise.second.exists_seq_tendsto_ae
  obtain ⟨ω,avg,lim⟩ := (law.and sub).exists
  have le (n : ℕ) : scoreMean n (fun i => hit δ (U i ω)) ≤
      Gates.square ((arm U true f).delta U LMTP.Fit.noise) n ω := by
    unfold Gates.square scoreMean
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i hi
    exact unitError h _ _ (bound n i ω (mem_range.mp hi))
  exact (hitMean h).not_ge (le_of_tendsto_of_tendsto'
    (avg.comp hk.tendsto_atTop) lim (fun n => le (k n)))

end
end CausalEconometrics.LTMLE
