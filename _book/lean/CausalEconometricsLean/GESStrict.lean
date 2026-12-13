import CausalEconometricsLean.GESGaussian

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

/-- Doubling only null estimates in the probability bound also covers
ties, which can prevent a deletion. The search uses unmodified estimates. -/
theorem strictLimit :
    Tendsto (fun n : ℕ => μ.real {w | ¬ Correct n p (r n w)}) atTop (𝓝 0) := by
  let Q := {q : Query V // Legal q}
  let u (q : Q) (n : ℕ) (w : Ω) := if p q = 0 then 2*r n w q else r n w q
  have aux := bicSimultaneousDecisions μ u (fun q => p q) (fun q => 4*C q)
  have iu : ∀ q n, Integrable (fun w => (u q n w-p q)^2) μ := by
    intro q n
    by_cases z : p q = 0
    · simpa [u,z,mul_pow] using (integrable q q.property n).const_mul (2^2 : ℝ)
    simpa [u,z] using integrable q q.property n
  have nb : ∀ q : Q, p q = 0 → ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*(∫ w, (u q n w)^2 ∂μ) ≤ 4*C q := by
    intro q z
    filter_upwards [nullBound q q.property z] with n hn
    simp only [u,z,if_true,mul_pow,integral_const_mul]
    linarith
  have all := aux iu nb (fun q z => by simpa [u,z] using signalMSE q q.property z)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds all
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  filter_upwards [eventually_gt_atTop 1] with n hn
  have gt : (1 : ℝ) < n := by exact_mod_cast hn
  have pos : 0 < cutoff n := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos (Real.log_pos gt) (zero_lt_one.trans gt))))
  refine measureReal_mono ?_
  intro w bad
  by_contra none
  apply bad
  intro q ok
  have eq : cutoff n < (u ⟨q,ok⟩ n w)^2 ↔ p q ≠ 0 := by
    by_contra h
    exact none ⟨⟨q,ok⟩,h⟩
  constructor
  · intro z
    have le := le_of_not_gt (mt eq.mp (not_not.mpr z))
    simp only [u,z,if_true] at le
    nlinarith
  intro ne
  simpa [u,ne] using eq.mpr ne

end CausalEconometrics.Discovery.GES
