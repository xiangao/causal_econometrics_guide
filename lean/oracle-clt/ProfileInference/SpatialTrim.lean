import ProfileInference.SpatialProfile

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

def inside (ε x : ℝ) : Prop := ε < x ∧ x < 1-ε

def Fit.keep (ε : ℝ) (F : Fit) :=
  inside ε F.cohort ∧ inside ε (F.exposure true) ∧ inside ε (F.exposure false)

open Classical in
def Fit.retain (ε : ℝ) (F : Fit) : ℝ := if F.keep ε then 1 else 0

theorem trimFloor {ε : ℝ} (he : 0 ≤ ε) {F : Fit} (h : F.keep ε) (w : Bool) :
    ε^2 < F.q w := by
  rw [sq,Fit.q]
  have a : ε < (if w then F.cohort else 1-F.cohort) := by
    cases w
    · simp only [Bool.false_eq_true,ite_false]
      linarith [h.1.2]
    exact h.1.1
  have b : ε < F.exposure w := by cases w; exact h.2.2.1; exact h.2.1.1
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos a.le b he (he.trans_lt a)

namespace Cell
variable {I Z : Type} [Fintype I] [Fintype Z] [DecidableEq Z]
    {D : Cell I} {p : I → ℝ} {z : I → Z} {U : Potential I}
    {K : Type} [Fintype K] [DecidableEq K] {later : I → K}

def retained (z : I → Z) (r : Z → ℝ) := fun i => r (z i)

theorem stratify (p : I → ℝ) (z : I → Z) (r : Z → ℝ) (x : I → ℝ) :
    moment (p * retained z r) x = ∑ k, r k * moment (part p z k) x := by
  rw [← splitMoment _ x z]
  apply sum_congr rfl
  intro k _
  rw [moment,moment,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : z i = k <;> simp [part,retained,e]
  ring

theorem stratifyMass (p : I → ℝ) (z : I → Z) (r : Z → ℝ) :
    total (p * retained z r) = total (risk p z * r) := by
  have e := stratify p z r (fun _ => 1)
  simp only [moment,mul_one] at e
  exact e.trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem restrictedDR (h : D.Identified p z U later) {F : Z → Fit}
    (r : Z → ℝ) (v : ∀ k, r k ≠ 0 → (F k).Valid)
    (ok : ∀ k, r k ≠ 0 → D.Correct (part p z k) (F k)) :
    avg (p * retained z r) (D.score z F) =
      avg (risk p z * r) (D.effects p z U) := by
  rw [avg,avg,stratifyMass,stratify]
  congr 1
  apply sum_congr rfl
  intro k _
  change r k * _ = (total (part p z k) * r k) * _
  by_cases a : r k = 0
  · simp [a]
  have e : avg (part p z k) (D.score z F) = D.effects p z U k := by
    rw [effects,← dr h.observed (h.overlap k) (h.trends k) (v k a) (ok k a)]
    exact agree fun i hi => by rw [score,(support hi).1]
  rw [← recover (h.overlap k).mass.ne',e]
  ring

theorem trimmedGap (h : D.Identified p z U later) {F : Z → Fit} {ε : ℝ} (he : 0 ≤ ε)
    (ok : ∀ k, (F k).keep ε → D.Correct (part p z k) (F k))
    (mass : total (risk p z * fun k => (F k).retain ε) ≠ 0) :
    let r := fun k => (F k).retain ε
    avg (p * retained z r) (D.score z F) - D.target p z U =
      (∑ k, risk p z k * r k * (D.effects p z U k - D.target p z U)) /
        total (risk p z * r) := by
  classical
  intro r
  have e (k : Z) (a : r k ≠ 0) : (F k).keep ε := by
    by_contra ne
    simp [r,Fit.retain,ne] at a
  rw [restrictedDR h r (fun k a w => (sq_nonneg ε).trans_lt (trimFloor he (e k a) w))
    (fun k a => ok k (e k a))]
  exact selectionGap _ _ _ mass

end Cell

end
end CausalEconometrics.Spatial
