import CausalEconometricsLean.GESStrict

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype V] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℕ → Ω → Query V → ℝ) (p C : Query V → ℝ)
    (integrable : ∀ q, Legal q → ∀ n, Integrable (fun w => (r n w q-p q)^2) μ)
    (nullBound : ∀ q, Legal q → p q = 0 → ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*(∫ w, (r n w q)^2 ∂μ) ≤ C q)
    (signalMSE : ∀ q, Legal q → p q ≠ 0 →
      Tendsto (fun n => ∫ w, (r n w q-p q)^2 ∂μ) atTop (𝓝 0))

include integrable nullBound signalMSE

/-- Chapter 21, Gaussian BIC and the two phases of equivalence search.
All starts, paths and ways of resolving ties between improving moves
are covered on the same event. We can discard singular designs with
vanishing probability. -/
theorem gesConsistency {g : Graph V} (dg : DAG g) {T : Matrix V V ℝ}
    (truth : Ratios T p) (faith : Faithful g p)
    (S : ℕ → Ω → Matrix V V ℝ)
    (design : Tendsto (fun n => μ.real {w | ¬ Ratios (S n w) (r n w)}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => μ.real {w | ∃ a b, Search (bic (S n w) n) a b ∧ ¬ Same g b})
      atTop (𝓝 0) := by
  have both := design.add (strictLimit μ r p C integrable nullBound signalMSE)
  rw [add_zero] at both
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds both
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  rintro w ⟨a,b,path,bad⟩
  by_cases valid : Ratios (S n w) (r n w)
  · right
    intro ok
    have signs := gaussianSigns (Nat.cast_pos.mpr hn) valid faith ok
    exact bad (recovery (gaussianPopulation truth faith) dg signs path).2
  exact Or.inl valid

end CausalEconometrics.Discovery.GES
