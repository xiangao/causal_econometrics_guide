import CausalEconometricsLean.GESLocal

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Filter
open scoped Topology Classical
variable [Fintype V] {S : V → V → ℝ}

/-- The whole search is correct inside a covariance neighborhood with
radius proportional to the square root of the squared BIC cutoff. -/
theorem radius (s : Regular S) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, ∀ T : V → V → ℝ, Matrix.IsSymm T →
      (D * ‖T-S‖)^2 ≤ cutoff n → Regular T ∧ Correct n (partialCorr S) (partialCorr T) := by
  obtain ⟨K,k,near⟩ := nearby s
  obtain ⟨δ,positive,ball⟩ := Metric.eventually_nhds_iff.mp near
  have small : ∀ᶠ n : ℕ in atTop, ∀ q, partialCorr S q ≠ 0 →
      cutoff n < (partialCorr S q)^2/2 := by
    apply eventually_all.mpr
    intro q
    by_cases h : partialCorr S q = 0
    · exact Eventually.of_forall fun _ no => (no h).elim
    filter_upwards [cutoffZero.eventually (gt_mem_nhds (half_pos (sq_pos_of_ne_zero h)))]
      with n p
    exact fun _ => p
  refine ⟨2*K,by linarith,?_⟩
  filter_upwards [small,cutoffZero.eventually (gt_mem_nhds (pow_pos positive 2)),
    eventually_gt_atTop 1] with n gap tiny hn
  intro T sym close
  have gt : (1 : ℝ) < n := by exact_mod_cast hn
  have pos : 0 < cutoff n := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos (Real.log_pos gt) (zero_lt_one.trans gt))))
  have inBall : dist T S < δ := by
    rw [dist_eq_norm]
    have le : ‖T-S‖ ≤ 2*K*‖T-S‖ := le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    exact le.trans_lt (lt_of_pow_lt_pow_left₀ 2 positive.le (close.trans_lt tiny))
  obtain ⟨regular,bounds⟩ := ball inBall
  refine ⟨⟨sym,regular⟩,?_⟩
  intro q ok
  obtain ⟨err,large⟩ := bounds q ok
  refine ⟨?_,fun ne => (gap q ne).trans (large ne)⟩
  intro zero
  rw [zero,sub_zero,Real.norm_eq_abs] at err
  have squared := pow_le_pow_left₀ (abs_nonneg _) err 2
  rw [sq_abs] at squared
  nlinarith

end CausalEconometrics.Discovery.GES
