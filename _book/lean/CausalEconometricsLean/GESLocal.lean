import CausalEconometricsLean.GESSmooth

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Filter
open scoped Topology Classical
variable [Fintype V] {S : V → V → ℝ}

theorem nearby (s : Regular S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ T : V → V → ℝ in 𝓝 S,
      (∀ P, 0 < covarianceMinor T P) ∧
      ∀ q, Legal q → ‖partialCorr T q - partialCorr S q‖ ≤ K * ‖T-S‖ ∧
        (partialCorr S q ≠ 0 → (partialCorr S q)^2/2 < (partialCorr T q)^2) := by
  let Q := {q : Query V // Legal q}
  choose c bound using fun q : Q => (corrDiff s q q.property).isBigO_sub.bound
  obtain ⟨u,hu⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 u,le_max_left _ _,?_⟩
  have pos : ∀ᶠ T : V → V → ℝ in 𝓝 S, ∀ P, 0 < covarianceMinor T P :=
    eventually_all.mpr fun P => (principalDiff (S := S) P).continuousAt.eventually
      (lt_mem_nhds (s.2 P))
  apply pos.and
  apply eventually_all.mpr
  intro q
  by_cases h : Legal q
  · have err := bound ⟨q,h⟩
    have gap : ∀ᶠ T : V → V → ℝ in 𝓝 S,
        partialCorr S q ≠ 0 → (partialCorr S q)^2/2 < (partialCorr T q)^2 := by
      by_cases z : partialCorr S q = 0
      · exact Eventually.of_forall fun _ nz => (nz z).elim
      have lt := half_lt_self (sq_pos_of_ne_zero z)
      filter_upwards [((corrDiff s q h).continuousAt.pow 2).eventually (lt_mem_nhds lt)]
        with T p
      exact fun _ => p
    filter_upwards [err,gap] with T m l
    exact fun _ => ⟨m.trans (mul_le_mul_of_nonneg_right
      (le_trans (hu (show c ⟨q,h⟩ ∈ Set.range c from ⟨⟨q,h⟩,rfl⟩)) (le_max_right 1 u)) (norm_nonneg _)),l⟩
  exact Eventually.of_forall fun _ yes => (h yes).elim

theorem cutoffZero : Tendsto (fun n : ℕ => cutoff n) atTop (𝓝 0) := by
  have small : Tendsto (fun n : ℕ => Real.log n/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa [cutoff] using (tendsto_const_nhds (x := (1:ℝ))).sub small.neg.rexp

end CausalEconometrics.Discovery.GES
