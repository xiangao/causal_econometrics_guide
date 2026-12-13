import CausalEconometricsLean.GESRadius

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Filter
open scoped Topology Classical
variable [Fintype V] {S : V → V → ℝ}
open MeasureTheory ProbabilityTheory

/-- One mean-square rate on the whole covariance suffices. The norm
on the finite product is the largest absolute entry. We include failures
of regularity in the error event, even if no search was attempted. -/
theorem covarianceConsistency {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Graph V} (dg : DAG g)
    (s : Regular S) (faith : Faithful g (partialCorr S))
    (T : ℕ → Ω → V → V → ℝ) (sym : ∀ n w, Matrix.IsSymm (T n w)) (C : ℝ)
    (integrable : ∀ n, Integrable (fun w => ‖T n w-S‖^2) μ)
    (rate : ∀ᶠ n : ℕ in atTop, (n:ℝ)*(∫ w, ‖T n w-S‖^2 ∂μ) ≤ C) :
    Tendsto (fun n : ℕ => μ.real {w | ¬ Regular (T n w) ∨
      ∃ a b, Search (bic (T n w) n) a b ∧ ¬ Same g b}) atTop (𝓝 0) := by
  obtain ⟨D,_,event⟩ := radius s
  have limit := bicFalseAddition μ (fun n w => D * ‖T n w-S‖) (D^2*C)
    (fun n => by simpa only [mul_pow] using (integrable n).const_mul (D^2))
    (by
      filter_upwards [rate] with n r
      simp only [mul_pow,integral_const_mul]
      linarith [mul_le_mul_of_nonneg_left r (sq_nonneg D)])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  filter_upwards [event,eventually_gt_atTop 0] with n good hn
  refine measureReal_mono ?_
  intro w bad
  by_contra no
  obtain ⟨reg,ok⟩ := good (T n w) (sym n w) (le_of_not_gt no)
  rcases bad with fail | ⟨a,b,run,wrong⟩
  · exact fail reg
  have signs := gaussianSigns (Nat.cast_pos.mpr hn) reg.ratios faith ok
  exact wrong (recovery (gaussianPopulation s.ratios faith) dg signs run).2

end CausalEconometrics.Discovery.GES
