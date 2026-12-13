import ProfileInference.HonestScale
import ProfileInference.HonestGrid

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Honest
noncomputable section

theorem deterministicBand {q A μ p : ℝ} (hq : 0 ≤ q) (hA : 0 ≤ A) (hm : |μ| ≤ A)
    (size : tail q ≤ p * tail (-A)) :
    1-p ≤ normal.real (band (A+q) μ) := by
  have u := oneSide hA hq size (abs_le.mp hm).2
  have v := oneSide hA hq size (show -μ ≤ A by linarith [(abs_le.mp hm).1])
  rw [neg_neg,sub_neg_eq_add] at v
  rw [bandMass (add_nonneg hA hq)]
  linarith [congrArg (fun z => p*z) (complementary μ)]

namespace Study
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (D : Ω → Study) (C : Ω → ℝ) {a k L s M θ u e δ : ℝ}

/-- A one-sided approximation error on standardized intervals. A bound
on the absolute CDF error suffices with twice that bound. -/
def Approx (P : Measure Ω) (Z : Ω → ℝ) (δ : ℝ) : Prop :=
  ∀ l r : ℝ, normal.real (Set.Icc l r) ≤ P.real {ω | Z ω ∈ Set.Icc l r} + δ

def badScale (D : Ω → Study) (s e : ℝ) : Set Ω :=
  {ω | (D ω).scale * (1+e) < s}

/-- Allow random, outcome-dependent scales and critical values.
Only underestimation of the entry scale needs a probability bound. -/
theorem plugIn (h : Sizes a k) (hs : 0 < s) (hu : |u| ≤ M)
    (he : 0 ≤ e) (small : inflated a e ≤ 1/2)
    (approx : Approx P (fun ω => ((D ω).center-θ-u)/s) δ)
    (hL : tail L ≤ k/2) (hc : ∀ ω, calibrated a k (M/(D ω).largest) L (C ω)) :
    1 - inflated a e - δ - P.real (badScale D s e) ≤
      P.real {ω | (D ω).pass M θ L (C ω)} := by
  have hm := (abs_nonneg u).trans hu
  have hp := inflatedPos h he
  have halfSize : inflated a e * tail (-(M/s)) ≤ 1/2 := by
    apply le_trans _ small
    exact mul_le_of_le_one_right hp.le (by linarith [complementary (M/s), tailPos (M/s)])
  obtain ⟨q,⟨hq,eq⟩,_⟩ := cutoffExists _ (mul_pos hp (tailPos _)) halfSize
  have bias : |u/s| ≤ M/s := by
    rw [abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right hu hs.le
  have low := deterministicBand hq (div_nonneg hm hs.le) bias eq.le
  let B := band (M/s+q) (u/s)
  let E := {ω | ((D ω).center-θ-u)/s ∈ B}
  let F := {ω | (D ω).pass M θ L (C ω)}
  have pr : normal.real B ≤ P.real E + δ := approx _ _
  have inc : E ⊆ F ∪ badScale D s e := by
    intro ω hω
    by_cases bad : ω ∈ badScale D s e
    · exact Or.inr bad
    left
    have ok : s ≤ (D ω).scale*(1+e) := le_of_not_gt bad
    have wide : s*q ≤ (D ω).scale*C ω := by
      rw [mul_comm, ← le_div_iff₀ hs, ← strictTail.le_iff_ge, eq]
      exact scaledCritical _ h hm hs he ok hL (hc ω)
    apply ((D ω).interval h hm hL (hc ω) θ).mpr
    obtain ⟨l,r⟩ := (show ((D ω).center-θ-u)/s ∈ band (M/s+q) (u/s) from hω)
    field_simp at l r
    rw [abs_le]
    constructor <;> linarith
  have b := (measureReal_mono (μ := P) inc).trans (measureReal_union_le _ _)
  change 1 - inflated a e ≤ normal.real B at low
  change _ ≤ P.real F
  linarith

end Study

end
end CausalEconometrics.Honest
