import ProfileInference.DIDEvent

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}

def never (D : Design I) (w : I → ℝ) := only D.g (fun c => decide (c = D.N)) w

/-- The remaining reference cells outside the never-treated group
are the single baseline dates. Each has zero residual moments. -/
theorem neverScore (h : F.Optimal y) (m : D.Anchor)
    {w : I → ℝ} (hw : Affine D.x w) {t : ℕ} (ht : t < D.N) :
    applyRow (D.never w) (y-F.pred) t = 0 := by
  let s := only D.g (fun c => decide (c ≠ D.N ∧ t+1=c)) w
  have k := rowScore h ((hw.within D.g).only (fun c => decide (c ≠ D.N ∧ t+1=c)))
  change ∑ j ∈ range D.N, applyRow (D.reference j s) (y-F.pred) j = 0 at k
  rw [sum_eq_single_of_mem t (mem_range.mpr ht)] at k
  · have e : applyRow (D.never w) (y-F.pred) t + applyRow (D.reference t s) (y-F.pred) t =
        applyRow (D.reference t w) (y-F.pred) t := by
      unfold applyRow
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [never,reference,only,s,m (D.g i)]
      by_cases a : D.g i = D.N <;> by_cases b : t+1 = D.g i <;> simp [a,b]
    rw [k,add_zero,timeScore h hw ht] at e
    exact e
  intro j _ hj
  apply sum_eq_zero
  intro i _
  by_cases a : D.g i = D.N
  · simp [s,reference,only,a]
  by_cases b : t+1 = D.g i
  · have n : j+1 ≠ D.g i := by omega
    simp [reference,only,m (D.g i),n,a]
  simp [reference,only,s,b]

theorem neverChange (h : F.Optimal y) (m : D.Anchor) {w p : I → ℝ}
    (hw : Affine D.x w) (bal : matchesX D.x p (D.never w))
    {j t : ℕ} (hj : j < D.N) (ht : t < D.N) :
    applyRow p F.b t - applyRow p F.b j =
      applyRow (D.never w) y t - applyRow (D.never w) y j := by
  have e (r : ℕ) (hr : r < D.N) :
      applyRow (D.never w) y r = (∑ i, D.never w i * F.a i) + applyRow p F.b r := by
    have k := neverScore h m hw hr
    rw [splitSeries,sub_eq_zero] at k
    rw [k]
    apply fitOnReference bal
    intro i hi
    by_cases a : D.g i = D.N
    · rw [m]; simp [a]
    exact False.elim (hi (by simp [never,only,a]))
  rw [e t ht,e j hj,add_sub_add_left_eq_sub]

def slopes (D : Design I) (p : I → ℝ) (keep : ℕ → Bool) :=
  lever (pool D.g keep) D.x (∑ i, p i*D.x i)

def overlap (D : Design I) (p : I → ℝ) (keep : ℕ → Bool) :=
  (pool D.g keep).Nonempty ∧
    (scatter (pool D.g keep) D.x ≠ 0 ∨ ∑ i, p i*D.x i = average (pool D.g keep) D.x)

def increments (D : Design I) (p : I → ℝ) (y : Panel I) (j : ℕ) :=
  changeFrom (applyRow (D.survivors j (D.slopes p (eligible j))) y) j

def pooled (D : Design I) (p : I → ℝ) (y : Panel I) (c t : ℕ) :=
  applyRow p y t - before (applyRow p y) c -
    (D.increments p y t + ∑ j ∈ Ico c t, D.increments p y j / (j+1 : ℝ))

def anchored (D : Design I) (p : I → ℝ) (y : Panel I) (j t : ℕ) :=
  let q := D.never (D.slopes p (fun a => decide (a = D.N)))
  applyRow p y t - applyRow p y j - (applyRow q y t - applyRow q y j)

/-- Equation 11, with optional time-invariant covariate interactions.
The same formula applies to cohort or individual intercepts. -/
theorem notYetFit (h : F.Optimal y) (m : D.Prefix) {c t : ℕ} (hc : 0 < c)
    (ht : c ≤ t) (hn : t < D.N) (mem : ∃ i, D.g i = c)
    (ok : ∀ j, c ≤ j → j ≤ t → D.overlap (share D.g c) (eligible j)) :
    applyRow (share D.g c) F.d t = D.pooled (share D.g c) y c t := by
  have e (j : ℕ) (a : c ≤ j) (b : j ≤ t) :
      changeFrom (applyRow (share D.g c) F.b) j = D.increments (share D.g c) y j :=
    commonChange h m (leverAffine _ _ _) (b.trans_lt hn) (hc.trans_le a)
      (leverMatches (shareMass mem) (ok j a b).1 (ok j a b).2)
  rw [prefixCell h m (localShare _ _ c) hc ht hn,path (applyRow _ F.b) hc ht,e t ht le_rfl,pooled]
  congr 2
  exact sum_congr rfl fun j hj => by rw [e j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2.le]

/-- Free leads and lags, with only the date before adoption omitted. -/
theorem neverFit (h : F.Optimal y) (m : D.Anchor) {j t : ℕ} (hc : j+1 < D.N)
    (ht : t ≠ j) (hn : t < D.N) (mem : ∃ i, D.g i = j+1)
    (ok : D.overlap (share D.g (j+1)) (fun a => decide (a = D.N))) :
    applyRow (share D.g (j+1)) F.d t = D.anchored (share D.g (j+1)) y j t := by
  rw [anchorCell h m (localShare _ _ _) hc ht hn,
    neverChange h m (leverAffine _ _ _) (leverMatches (shareMass mem) ok.1 ok.2)
      (show j < D.N by omega) hn]
  rfl

end Design

end
end CausalEconometrics.ETWFE
