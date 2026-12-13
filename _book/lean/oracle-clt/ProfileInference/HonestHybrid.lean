import ProfileInference.HonestQuantile
import ProfileInference.HonestProgram

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

/-- k is the first-stage size, a is the total size. -/
def adjusted (a k : ℝ) := (a-k)/(1-k)

structure Sizes (a k : ℝ) : Prop where
  first : 0 < k
  order : k < a
  small : a ≤ 1/2

namespace Sizes
variable {a k : ℝ} (h : Sizes a k)
include h

theorem adjustedEq : adjusted a k * (1-k) = a-k :=
  div_mul_cancel₀ _ (by linarith [h.order,h.small])

theorem bounds : 0 < adjusted a k ∧ adjusted a k < a := by
  unfold adjusted
  have d : 0 < 1-k := by linarith [h.order,h.small]
  exact ⟨div_pos (sub_pos.mpr h.order) d, (div_lt_iff₀ d).mpr
    (by nlinarith [h.first,h.small])⟩

theorem leastFavorable : ∃! L, 0 ≤ L ∧ tail L = k / 2 :=
  cutoffExists _ (by linarith [h.first]) (by linarith [h.order,h.small])

end Sizes

/-- Truncation at -b and L. The critical value is characterized by
the fraction of probability above it inside that interval. -/
def calibrated (a k b L c : ℝ) : Prop :=
  tail c - tail L = adjusted a k * (tail (-b) - tail L)

variable {a k b L c A : ℝ}

theorem modifiedBound (h : Sizes a k) (hb : 0 ≤ b) (hL : tail L ≤ k/2) :
    tail L + adjusted a k * (tail (-b) - tail L) ≤ a * tail (-b) := by
  have t : 1/2 ≤ tail (-b) := by rw [← half]; exact tailAnti (by linarith)
  have u := h.bounds.2.trans_le h.small
  have p : (1-adjusted a k) * (k/2) = (a-adjusted a k)/2 := by
    linarith [h.adjustedEq]
  linarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ 1-adjusted a k by linarith),
    mul_le_mul_of_nonneg_left t (sub_nonneg.mpr h.bounds.2.le)]

theorem criticalExists (h : Sizes a k) (hb : 0 ≤ b) (hL : tail L ≤ k/2) :
    ∃! c, 0 ≤ c ∧ calibrated a k b L c := by
  let q := tail L + adjusted a k * (tail (-b) - tail L)
  have t : 1/2 ≤ tail (-b) := by rw [← half]; exact tailAnti (by linarith)
  have pos : 0 < q := add_pos (tailPos L) (mul_pos h.bounds.1 (by linarith [h.order,h.small]))
  have small : q ≤ 1/2 := by
    apply (modifiedBound h hb hL).trans
    exact (mul_le_of_le_one_right (h.first.trans h.order).le
      (by linarith [complementary b,tailPos b] : tail (-b) ≤ 1)).trans h.small
  obtain ⟨r,⟨hr,eq⟩,_⟩ := cutoffExists _ pos small
  unfold q at eq
  refine ⟨r,⟨hr,by unfold calibrated; linarith⟩,fun x hx => strictTail.injective ?_⟩
  have he := hx.2
  unfold calibrated at he
  linarith

theorem criticalBounds (h : Sizes a k) (hb : 0 ≤ b) (hL : tail L ≤ k/2)
    (hc : calibrated a k b L c) : 0 ≤ c ∧ c ≤ L := by
  obtain ⟨r,⟨hr,eq⟩,_⟩ := criticalExists h hb hL
  unfold calibrated at eq hc
  have e : c = r := strictTail.injective (by linarith)
  have t : 1/2 ≤ tail (-b) := by rw [← half]; exact tailAnti (by linarith)
  exact ⟨e.symm ▸ hr,strictTail.le_iff_ge.mp (by
    linarith [mul_nonneg h.bounds.1.le (show 0 ≤ tail (-b) - tail L by
      linarith [h.order,h.small])])⟩

theorem criticalSize (h : Sizes a k) (hb : 0 ≤ b) (hL : tail L ≤ k/2)
    (hc : calibrated a k b L c) (hle : b ≤ A) : tail c ≤ a * tail (-A) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (tailAnti (neg_le_neg hle)) (h.first.trans h.order).le)
  unfold calibrated at hc
  linarith [modifiedBound h hb hL]

theorem exactSize (h : Sizes a k) (hL : tail L = k/2) (hc : calibrated a k 0 L c) :
    tail c = a/2 := by
  rw [calibrated, neg_zero, half, hL] at hc
  linarith [h.adjustedEq]

namespace Study
variable (D : Study)

theorem widths {M : ℝ} (hm : 0 ≤ M) :
    0 ≤ M / D.largest ∧ M / D.largest ≤ M / D.scale :=
  ⟨div_nonneg hm D.maxPos.le, div_le_div_of_nonneg_left hm D.scalePos (D.bound _ (Nat.zero_le _))⟩

/-- Normalized positive and negative entry rows and the floor from
the other inequalities. Each sign wins exactly above the floor. -/
theorem activeSide {M : ℝ} (hm : 0 ≤ M) (z : ℝ) :
    max ((z-M)/D.scale) (max ((-z-M)/D.scale) (-M/D.largest)) = (z-M)/D.scale ↔
      -(M/D.largest) ≤ (z-M)/D.scale := by
  rw [max_eq_left_iff, max_le_iff, neg_div]
  refine ⟨And.right, fun e => ⟨?_,e⟩⟩
  have h := (neg_le_neg (D.widths hm).2).trans e
  rw [← neg_div, div_le_div_iff_of_pos_right D.scalePos] at h
  rw [div_le_div_iff_of_pos_right D.scalePos]
  linarith

def pass (M θ L c : ℝ) : Prop :=
  D.statistic M θ ≤ L ∧ D.statistic M θ ≤ max 0 c

theorem interval (h : Sizes a k) {M : ℝ} (hm : 0 ≤ M) (hL : tail L ≤ k/2)
    (hc : calibrated a k (M/D.largest) L c) (θ : ℝ) :
    D.pass M θ L c ↔ |D.center-θ| ≤ M + D.scale*c := by
  obtain ⟨lo,hi⟩ := criticalBounds h (D.widths hm).1 hL hc
  rw [pass, max_eq_right lo, and_iff_right_of_imp (fun e => e.trans hi), D.invert hm lo]

end Study

end
end CausalEconometrics.Honest
