import ProfileInference.HonestCoverage

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

/- Start with the unaggregated influence contribution for each
county and coefficient. Use the same linear map on both indices. -/
variable {I K : Type} [Fintype I] [Fintype K]

def event (w : K → ℝ) (x : K → ℝ) := ∑ k, w k * x k
def joint (w v : K → ℝ) (V : K → K → ℝ) :=
  ∑ k, ∑ l, w k * v l * V k l

theorem countyCov (w v : K → ℝ) (z : I → K → ℝ) :
    joint w v (fun k l => ∑ i, z i k * z i l) = ∑ i, event w (z i) * event v (z i) := by
  unfold joint event
  rw [sum_comm]
  simp only [mul_sum]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset I))]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

theorem entryRows (pre post : K → ℝ) (z : I → K → ℝ) :
    joint (pre+post) (pre+post) (fun k l => ∑ i, z i k * z i l) =
      ∑ i, (event pre (z i) + event post (z i))^2 := by
  simp [countyCov,event,add_mul,sum_add_distrib,sq]

/-- A mismatched scale can lead to undercoverage even before
introducing smoothness restrictions or a grid. -/
theorem wrongScale {a c r : ℝ} (hc : 0 < c) (h : tail c = a/2)
    (hr : 0 ≤ r) (low : r < 1) : normal.real (band (r*c) 0) < 1-a := by
  rw [bandMass (mul_nonneg hr hc.le),add_zero,sub_zero]
  linarith [strictTail (mul_lt_of_lt_one_left hc low)]

end
end CausalEconometrics.Honest
