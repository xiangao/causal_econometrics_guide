import ProfileInference.DIDBook

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}

def neverTrend (D : Design I) (p : I → ℝ) (y : Panel I) :=
  applyRow (D.never (D.slopes p (fun a => decide (a = D.N)))) y

def baselineGap (D : Design I) (p : I → ℝ) (y : Panel I) (j : ℕ) :=
  let gap := fun r => applyRow p y r - D.neverTrend p y r
  gap j - before gap (j+1)

def poolGap (D : Design I) (p : I → ℝ) (y : Panel I) (c t : ℕ) :=
  let diff := fun r => changeFrom (D.neverTrend p y) r - D.increments p y r
  diff t + ∑ j ∈ Ico c t, diff j / (j+1 : ℝ)

theorem comparisonBreakdown (D : Design I) (p : I → ℝ) (y : Panel I)
    {j t : ℕ} (ht : j+1 ≤ t) :
    D.pooled p y (j+1) t - D.anchored p y j t =
      D.baselineGap p y j + D.poolGap p y (j+1) t := by
  have e := path (D.neverTrend p y) (Nat.succ_pos j) ht
  change applyRow p y t - before (applyRow p y) (j+1) - _ -
    (applyRow p y t - applyRow p y j - (D.neverTrend p y t - D.neverTrend p y j)) = _
  simp only [baselineGap,poolGap,subtractSeries,sub_div,sum_sub_distrib]
  linarith

/-- The two regressions use the same data, with different sets
of free interactions. Intercept types can differ too. -/
theorem fittedGap (h : F.Optimal y) (m : D.Prefix)
    {E : Design I} {L : E.Fit} (k : L.Optimal y) (n : E.Anchor)
    (eg : E.g = D.g) (ex : E.x = D.x) (en : E.N = D.N)
    {j t : ℕ} (ht : j+1 ≤ t) (hn : t < D.N) (mem : ∃ i, D.g i = j+1)
    (ok : ∀ r, j+1 ≤ r → r ≤ t → D.overlap (share D.g (j+1)) (eligible r))
    (oa : E.overlap (share E.g (j+1)) (fun a => decide (a = E.N))) :
    let p := share D.g (j+1)
    applyRow p F.d t - applyRow p L.d t = D.baselineGap p y j + D.poolGap p y (j+1) t := by
  have em : ∃ i, E.g i = j+1 := eg.symm ▸ mem
  have he := neverFit k n (j := j) (t := t) (by omega) (by omega) (by omega) em oa
  simp only [anchored,never,slopes,eg,ex,en] at he
  dsimp only
  rw [notYetFit h m (Nat.succ_pos j) ht hn mem ok,he]
  exact comparisonBreakdown D _ _ ht

theorem noPretest (F : D.Fit) (m : D.Prefix) {c t : ℕ} (ht : t < c) :
    applyRow (share D.g c) F.d t = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases e : D.g i = c
  · rw [F.zero t i (by rw [m,e]; simp [ht]),mul_zero]
  simp [share,only,e]

end Design

end
end CausalEconometrics.ETWFE
