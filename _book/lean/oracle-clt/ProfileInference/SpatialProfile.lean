import ProfileInference.SpatialRank

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

namespace Cell
variable {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq Z]
    (D : Cell I) (p : I → ℝ) (z : I → Z) (U : Potential I)

def score (F : Z → Fit) (i : I) := D.signal (F (z i)) i

def effects (k : Z) := D.effect (part p z k) U

def risk (k : Z) := total (part p z k)

def target := avg (risk p z) (D.effects p z U)

theorem riskTotal : total (risk p z) = total p := splitTotal p z

theorem eq12 : D.target p z U = avg p (fun i => D.effects p z U (z i)) := by
  rw [target,avg,avg,riskTotal,← splitMoment p _ z]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [risk,total,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : z i = k <;> simp [part,h]

theorem scoreTotal (F : Z → Fit) :
    moment p (D.score z F) = ∑ k, moment (part p z k) (D.signal (F k)) := by
  rw [← splitMoment p _ z]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  by_cases h : z i = k <;> simp [part,score,h]

variable {D p z U} {K : Type} [Fintype K] [DecidableEq K] {later : I → K}

structure Identified (D : Cell I) (p : I → ℝ) (z : I → Z)
    (U : Potential I) (later : I → K) : Prop where
  observed : D.Consistent U
  overlap : ∀ k, D.Overlap (part p z k)
  trends : ∀ k, D.Parallel (part p z k) U later

theorem standardized (h : D.Identified p z U later) {F : Z → Fit}
    (v : ∀ k, (F k).Valid) (ok : ∀ k, D.Correct (part p z k) (F k)) :
    avg p (D.score z F) = D.target p z U := by
  rw [target,avg,avg,riskTotal,scoreTotal]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← recover (h.overlap k).mass.ne',dr h.observed (h.overlap k) (h.trends k) (v k) (ok k)]
  rfl

end Cell

variable {I : Type} [Fintype I]

/-- Change in the estimand from weighting profiles by selection.
This covers both restricting to observed treated/exposed rows and
dropping covariate profiles after a propensity fit. -/
theorem selectionGap (p r x : I → ℝ) (h : total (p*r) ≠ 0) :
    avg (p*r) x - avg p x = (∑ i, p i * r i * (x i - avg p x)) / total (p*r) := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  change _ = (moment (p*r) x - total (p*r) * avg p x) / _
  rw [sub_div,mul_div_cancel_left₀ _ h]
  rfl

end
end CausalEconometrics.Spatial
