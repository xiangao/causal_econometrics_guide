import ProfileInference.StaggeredFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Design
variable {I T G J : Type} [Fintype I] [Fintype T] [Fintype J] (D : Design I T G J)

def drift (c : Option G → ℝ) (it : I × T) := c (D.group it.1) * D.clock it.2

def setTrend (p : D.Params) (c : Option G → ℝ) : D.Params := (p.1, p.2.1, c, p.2.2.2)

theorem partialLoss (p : D.Params) (c : Option G → ℝ) (y : I × T → ℝ) :
    loss (D.matrix true) y (D.setTrend p c) =
      loss (D.matrix false) (y - D.drift c) p := by
  apply sum_congr rfl
  intro it _
  change (y it - D.predict true (D.setTrend p c) it)^2 =
    ((y - D.drift c) it - D.predict false p it)^2
  simp [predict, nuisance, drift, setTrend]
  ring

theorem partialFit {y : I × T → ℝ} {p : D.Params} (h : Best (D.matrix true) y p) :
    Best (D.matrix false) (y - D.drift p.2.2.1) p := by
  intro q
  rw [← D.partialLoss p, ← D.partialLoss q]
  exact h _

/-- Project the fitted cohort trends on the design without trends.
Its slopes are exactly the differences between the two fits. -/
theorem trendDifference (a : D.Anchors false) (r : D.CellRank) (y : I × T → ℝ)
    (p : D.Params) (hp : Best (D.matrix true) y p) :
    (ols (D.matrix false) y).2.2.2 - p.2.2.2 =
      (ols (D.matrix false) (D.drift p.2.2.1)).2.2.2 := by
  have eq := D.slopeUnique a r _ p (D.partialFit hp)
  rw [map_sub, Prod.snd_sub, Prod.snd_sub, Prod.snd_sub] at eq
  rw [← eq, sub_sub_cancel]

end Design

end
end CausalEconometrics.Staggered
