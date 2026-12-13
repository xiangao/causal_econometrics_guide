import ProfileInference.DIDWeights

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}

def Prefix (D : Design I) := ∀ c t, D.ref c t = decide (t < c)
def Anchor (D : Design I) := ∀ c t, D.ref c t = decide (c = D.N ∨ t+1 = c)

def eligible (t c : ℕ) := decide (t < c)
def survivors (D : Design I) (t : ℕ) (w : I → ℝ) := only D.g (eligible t) w

theorem survivorScore (h : F.Optimal y) (m : D.Prefix)
    {w : I → ℝ} (hw : Affine D.x w) {t : ℕ} (ht : t < D.N) :
    applyRow (D.survivors t w) (y-F.pred) t = 0 := by
  unfold Prefix at m
  have k := timeScore h hw ht
  simp only [reference,m] at k
  exact k

/-- At date t the earlier residuals of survivors sum to zero against
every common slope. Completed cohorts can be subtracted using their
own intercept and slope equations. -/
theorem survivorHistory (h : F.Optimal y) (m : D.Prefix)
    {w : I → ℝ} (hw : Affine D.x w) {t : ℕ} (ht : t < D.N) :
    ∑ j ∈ range t, applyRow (D.survivors t w) (y-F.pred) j = 0 := by
  unfold Prefix at m
  let drop := only D.g (fun c => decide (c ≤ t)) w
  have e := rowScore h ((hw.within D.g).only (fun c => decide (c ≤ t)))
  have small : ∑ j ∈ range t, applyRow (D.reference j drop) (y-F.pred) j = 0 := by
    refine Eq.trans (sum_subset (s₁ := range t) (s₂ := range D.N)
      (range_mono ht.le) ?_) e
    intro j _ hj
    have le : t ≤ j := not_lt.mp (fun l => hj (mem_range.mpr l))
    apply sum_eq_zero
    intro i _
    by_cases a : j < D.g i
    · have k : ¬D.g i ≤ t := not_le.mpr (le.trans_lt a)
      simp [reference,only,drop,k]
    simp [reference,only,m,a]
  have step (j : ℕ) (hj : j ∈ range t) :
      applyRow (D.survivors t w) (y-F.pred) j + applyRow (D.reference j drop) (y-F.pred) j =
        applyRow (D.reference j w) (y-F.pred) j := by
    unfold applyRow
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases a : t < D.g i
    · simp [reference,survivors,eligible,m,only,drop,a,(mem_range.mp hj).trans a,not_le.mpr a]
    simp [reference,survivors,eligible,m,only,drop,a,le_of_not_gt a]
  have k := sum_congr rfl step
  rw [sum_add_distrib,small,add_zero] at k
  exact k.trans (sum_eq_zero fun j hj => timeScore h hw ((mem_range.mp hj).trans ht))

theorem fitOnReference {p q : I → ℝ} (bal : matchesX D.x p q) (j : ℕ)
    (ref : ∀ i, q i ≠ 0 → D.ref (D.g i) j = true) :
    applyRow q F.pred j = (∑ i, q i * F.a i) + applyRow p F.b j := by
  unfold applyRow
  rw [← bal _ (F.time j),← sum_add_distrib]
  exact sum_congr rfl fun i _ => by
    by_cases e : q i = 0
    · simp [e]
    simp [Fit.pred,F.zero j i (ref i e),mul_add]

theorem commonChange (h : F.Optimal y) (m : D.Prefix) {p w : I → ℝ}
    (hw : Affine D.x w) {t : ℕ} (ht : t < D.N) (hp : 0 < t)
    (bal : matchesX D.x p (D.survivors t w)) :
    changeFrom (applyRow p F.b) t = changeFrom (applyRow (D.survivors t w) y) t := by
  let q := D.survivors t w
  let c := ∑ i, q i * F.a i
  have e (j : ℕ) (hj : j ≤ t) :
      applyRow q F.pred j = applyRow p F.b j - (-c) := by
    rw [sub_neg_eq_add,add_comm]
    apply fitOnReference bal
    intro i hi
    by_cases k : t < D.g i
    · rw [m]; simp [hj.trans_lt k]
    exact False.elim (hi (by simp [survivors,only,eligible,k]))
  rw [scoreChange _ _ _ _ (survivorScore h m hw ht) (survivorHistory h m hw ht)]
  change changeFrom _ t = changeFrom (applyRow q F.pred) t
  rw [changeFrom,changeFrom,e t le_rfl,subtractConst hp (fun j hj => e j hj.le)]
  ring

end Design

end
end CausalEconometrics.ETWFE
