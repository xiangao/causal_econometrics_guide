import ProfileInference.EventSerial

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

/-- A triangular array of fixed designs and finite error laws. Group labels mark
units. Cross-unit orthogonality suffices and dates within a unit may be dependent. -/
theorem consistent {I S : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Fintype (S n)]
    (p : ∀ n, S n → ℝ) (u : ∀ n, S n → I n → ℝ)
    (g : ∀ n, I n → ℕ) (w : ∀ n, I n → ℝ) (z : ∀ n, S n → ℝ)
    (hp : ∀ n s, 0 ≤ p n s)
    (hz : ∀ n s, z n s = innerRow (w n) (u n s))
    (M : ℝ) (h : ∀ n i j, |moment (p n) (u n) i j| ≤ M)
    (hc : ∀ n i j, g n i ≠ g n j → moment (p n) (u n) i j = 0)
    (hm : Tendsto (fun n => withinMass (g n) (w n)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => tailMass (p n) (z n) ε) atTop (𝓝 0) := by
  have limit : Tendsto (fun n => withinMass (g n) (w n) * M / ε^2) atTop (𝓝 0) := by
    simpa using (hm.mul_const M).div_const (ε^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit ?_ ?_
  · intro n
    exact sum_nonneg fun s _ => by split <;> simp [hp]
  · intro n
    refine (tailBound _ _ (hp n) he).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
    simp_rw [hz]
    exact varianceBound (g n) (p n) (u n) (w n) M (h n) (hc n)

/-- Difference in differences with two independent units. Each has two
unit-variance errors and within-unit covariance r. -/
def twoBlocks (r : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![1,r,0,0],![r,1,0,0],![0,0,1,r],![0,0,r,1]]

theorem serialDID {S : Type} [Fintype S] (r : ℝ) (p : S → ℝ) (u : S → Fin 4 → ℝ)
    (h : moment p u = twoBlocks r) :
    ∑ s, p s * (innerRow ![-1,1,1,-1] (u s))^2 = 4*(1-r) := by
  rw [exactVariance,h]
  norm_num [Fin.sum_univ_succ,twoBlocks]
  ring

end
end CausalEconometrics.DynamicDID
