import ProfileInference.IPTWRank

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

open Influence

/-- A pathwise quantile limit for fitted log weights. The true weights
need only satisfy frequency limits on either side of the quantile. -/
theorem capLimit (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (q τ : ℝ)
    (r : ∀ᶠ n in atTop, rank n (y n) (u n) τ)
    (learn : Tendsto (fun n => error n x (y n)) atTop (𝓝 0))
    (left : ∀ a < q, ∃ p < τ,
      Tendsto (fun n => scoreMean n (fun i => below (x i) a)) atTop (𝓝 p))
    (right : ∀ b, q < b → ∃ p, τ < p ∧
      Tendsto (fun n => scoreMean n (fun i => through (x i) b)) atTop (𝓝 p)) :
    Tendsto u atTop (𝓝 q) := by
  have one := tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have t : Tendsto (fun _ : ℕ => τ) atTop (𝓝 τ) := tendsto_const_nhds
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,hab,hb⟩ := exists_between ha
    obtain ⟨p,hp,lim⟩ := left b hb
    have lt := Tendsto.eventually_lt (lim.add (learn.div_const (b-a))) (t.sub one)
      (by simpa using hp)
    filter_upwards [r,lt] with n rn h
    by_contra! he
    have e : error n (y n) x = error n x (y n) := by
      unfold error
      simp_rw [abs_sub_comm (y n _) (x _)]
    have l := cdfBound hab (y n) x n
    rw [e] at l
    exact h.not_ge (rn.2.trans (((cdfMono he (y n) n).2).trans l))
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  obtain ⟨p,hp,lim⟩ := right a ha
  have lt := Tendsto.eventually_lt ((t.add one).add (learn.div_const (b-a))) lim
    (by simpa using hp)
  filter_upwards [r,lt] with n rn h
  by_contra! he
  exact h.not_ge ((cdfBound hab x (y n) n).trans
    (add_le_add_left (((cdfMono he (y n) n).1).trans rn.1) _))

end
end CausalEconometrics.IPTW
