import ProfileInference.QMLRisk
import ProfileInference.QMLConsistency
import ProfileInference.QMLRatio

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I Θ Ω : Type} [Fintype I] [MeasurableSpace Ω]
  [TopologicalSpace Θ] [CompactSpace Θ] {P : Measure Ω}

/-- Risk on a fixed unit, which can be used to fit the parameters.
An intercept can be included among the coordinates of X. -/
theorem plugIn {X : Ω → I → ℝ} (hx : ∀ i, MemLp (fun ω => X ω i) 2 P)
    {L : Ω → ℝ} (hl : MemLp L 2 P) (a : Θ → I → ℝ)
    (ha : ∀ i, Continuous fun t => a t i)
    {θ : Θ} {fit : ℕ → Ω → Θ}
    (hm : ∀ n i, AEStronglyMeasurable (fun ω => a (fit n ω) i) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => fit n ω) atTop (𝓝 θ)) :
    Tendsto (fun n => mse P (fun ω => linear (a (fit n ω)) (X ω)) L)
      atTop (𝓝 (mse P (fun ω => linear (a θ) (X ω)) L)) := by
  choose C hc using fun i => isCompact_univ.exists_bound_of_continuousOn (ha i).continuousOn
  let bound := fun ω => (∑ i, C i * |X ω i|) + |L ω|
  have hi : MemLp bound 2 P :=
    (memLp_finsetSum _ fun i _ => (hx i).abs.const_mul (C i)).add hl.abs
  apply tendsto_integral_of_dominated_convergence (fun ω => (bound ω)^2) _ hi.integrable_sq
  · intro n
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      apply sq_le_sq.mpr
      apply le_trans _ (le_abs_self _)
      apply (abs_sub _ _).trans
      apply add_le_add_left
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hc i (fit n ω) (Set.mem_univ _))
        (abs_nonneg _)
  · filter_upwards [h] with ω hω
    have cont : Continuous (fun t => (linear (a t) (X ω) - L ω)^2) := by
      unfold linear
      fun_prop
    exact (cont.tendsto θ).comp hω
  · intro n
    have m : AEStronglyMeasurable (fun ω => linear (a (fit n ω)) (X ω)) P :=
      Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hm n i).mul (hx i).aestronglyMeasurable
    exact (m.sub hl.aestronglyMeasurable).pow 2

/-- Under exchangeability, expected compound risk equals n times the risk
on the first unit. A fixed positive per-unit gap survives the ε=1 scaling. -/
theorem persistentGap {r : ℕ → ℝ} {R O : ℝ} (ho : 0 ≤ O) (hg : O < R)
    (h : Tendsto r atTop (𝓝 R)) :
    0 < (R-O)/(O+1) ∧ Tendsto (fun n : ℕ =>
      (n*r n - n*O)/(n*O+n)) atTop (𝓝 ((R-O)/(O+1))) := by
  refine ⟨div_pos (sub_pos.mpr hg) (by positivity),?_⟩
  apply ((h.sub_const O).div_const (O+1)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  change (r n-O)/(O+1) = _
  rw [← mul_div_mul_left (r n-O) (O+1) hn',mul_sub,mul_add,mul_one]

end
end CausalEconometrics.EventQML
