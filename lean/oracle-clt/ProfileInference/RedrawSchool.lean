import ProfileInference.RedrawBlocks
import ProfileInference.RedrawGroup
import ProfileInference.RedrawCovariance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula
variable {K J : Type} [Fintype K] [DecidableEq K]
  [Fintype J] [DecidableEq J]

def response (d u : K → ℝ) (H : K → K → ℝ) (a β : ℝ) (π : Equiv.Perm K) (i : K) :=
  a*d (π i) + β*score (H i) d π + u i

/-- A sharp null for both effects. The statistic may recompute its
covariance or refit nuisance coefficients for each adjusted outcome. -/
theorem joint (d u : K → ℝ) (H : K → K → ℝ) (a β : ℝ)
    (stat : (K → ℝ) → Equiv.Perm K → ℝ) {α : ℝ} (ha : 0 ≤ α) :
    avg (fun v : Option J → Equiv.Perm K =>
      Lottery.mark (stat (fun i => response d u H a β (v none) i
        - a*d (v none i) - β*score (H i) d (v none))) α
        (compose (Equiv.Perm K) J v) none) ≤ α := by
  have e (π : Equiv.Perm K) (i : K) :
      response d u H a β π i - a*d (π i) - β*score (H i) d π = u i := by
    unfold response
    ring
  simp_rw [e]
  exact size _ ha

def strata (F : Finset K) (i : K) : Option K := if i ∈ F then some i else none

omit [Fintype K] in
theorem fixedLabel (F : Finset K) (π : blocks (strata F)) (i : F) :
    π.val i = i.val := by
  have e := π.property i
  simp only [strata,i.property,ite_true] at e
  split at e <;> simp_all

/-- Condition on all focal labels. A different arbitrary own-treatment
response is allowed at each school. Only focal outcomes enter this test. -/
theorem focal (F : Finset K) [Fintype (blocks (strata F))]
    (d : K → ℝ) (u : K → ℝ → ℝ) (H : K → K → ℝ) (β : ℝ)
    (y : blocks (strata F) → K → ℝ)
    (h : ∀ π, ∀ i : F, y π i = u i (d (π.val i)) + β*score (H i) d π.val)
    (stat : (F → ℝ) → blocks (strata F) → ℝ) {α : ℝ} (ha : 0 ≤ α) :
    avg (fun v : Option J → blocks (strata F) =>
      Lottery.mark (stat (fun i : F => y (v none) i - β*score (H i) d (v none).val))
        α (compose (blocks (strata F)) J v) none) ≤ α := by
  simp_rw [h,add_sub_cancel_right,fixedLabel]
  exact size _ ha

omit [DecidableEq K] in
theorem adjusted (d u : K → ℝ) (H : K → K → ℝ) (a β : ℝ) (π : Equiv.Perm K) (i : K) :
    response d u H a β π i =
    a*d (π i) + β*score (H i) (net d) π + (u i + β*((∑ j, H i j)*avg d)) := by
  rw [response,exposure]
  ring

end
end CausalEconometrics.Redraw
