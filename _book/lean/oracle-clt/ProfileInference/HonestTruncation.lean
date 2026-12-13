import ProfileInference.HonestHybrid

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

/-- The probability in the truncated tail above c is exactly the
modified size times the Gaussian mass retained between -b and L. -/
theorem conditionalCut {a k b L c : ℝ} (h : Sizes a k) (hb : 0 ≤ b)
    (hl : tail L ≤ k/2) (hc : calibrated a k b L c) :
    normal.real (Set.Icc c L) =
      adjusted a k * normal.real (Set.Icc (-b) L) := by
  have e := criticalBounds h hb hl hc
  rw [mass e.2, mass (by linarith [e.1,e.2]),neg_neg,
    show 1-tail (-c) = tail c by linarith [complementary c],
    show 1-tail b = tail (-b) by linarith [complementary b]]
  exact hc

namespace Study
variable (D : Study)

def signedMax (M z : ℝ) :=
  max ((z-M)/D.scale) (max ((-z-M)/D.scale) (-M/D.largest))

theorem twoSigns (M θ : ℝ) : D.statistic M θ = D.signedMax M (D.center-θ) := by
  rw [statistic,signedMax,abs_eq_max_neg,← max_sub_sub_right, ← max_div_div_right D.scalePos.le,
    max_assoc]

/-- Moving along the selected row until its standardized value is v
changes the opposite row too. All remaining post moments can be
eliminated again, irrespective of their covariance with this row. -/
theorem selectedSlice {M : ℝ} (hm : 0 ≤ M) (v L : ℝ) :
    (D.signedMax M (D.scale*v+M) = v ∧ D.signedMax M (D.scale*v+M) ≤ L) ↔
    v ∈ Set.Icc (-(M/D.largest)) L := by
  have e := D.activeSide hm (D.scale*v+M)
  have hv : (D.scale*v+M-M)/D.scale = v := by rw [add_sub_cancel_right,mul_div_cancel_left₀ _ D.scalePos.ne']
  change D.signedMax M (D.scale*v+M) = (D.scale*v+M-M)/D.scale ↔ _ at e
  rw [hv] at e
  constructor
  · rintro ⟨eq,h⟩
    exact ⟨e.mp eq, eq ▸ h⟩
  · intro h
    exact ⟨e.mpr h.1, (e.mpr h.1).le.trans h.2⟩

end Study

end
end CausalEconometrics.Honest
