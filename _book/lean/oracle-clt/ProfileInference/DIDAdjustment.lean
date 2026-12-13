import ProfileInference.DIDComparison

namespace CausalEconometrics.ETWFE
noncomputable section
open Finset

namespace Design
variable {I : Type} [Fintype I] {D : Design I} {F : D.Fit} {y : Panel I}

def trend (y : Panel I) (j t : ℕ) (i : I) := y t i - y j i

def controlOLS (D : Design I) (z f : I → ℝ) :=
  Affine D.x f ∧ ∀ w, Affine D.x w → ∑ i, D.never w i * (z i - f i) = 0

def dr (p odds z f : I → ℝ) :=
  (∑ i, p i*(z i-f i)) - ∑ i, odds i*(z i-f i)

/-- At the fitted control regression the prediction error sums
to zero against the affine weights reproducing the treated mean. -/
theorem regressionCell (h : F.Optimal y) (m : D.Anchor) {j t : ℕ} (hc : j+1 < D.N)
    (ht : t ≠ j) (hn : t < D.N) (mem : ∃ i, D.g i = j+1)
    (ok : D.overlap (share D.g (j+1)) (fun a => decide (a = D.N)))
    {f : I → ℝ} (fit : D.controlOLS (trend y j t) f) :
    applyRow (share D.g (j+1)) F.d t =
      ∑ i, share D.g (j+1) i * (trend y j t i - f i) := by
  let p := share D.g (j+1)
  let w := D.slopes p (fun a => decide (a = D.N))
  have bal : matchesX D.x p (D.never w) := leverMatches (shareMass mem) ok.1 ok.2
  have e := fit.2 w (leverAffine _ _ _)
  simp_rw [mul_sub,sum_sub_distrib] at e
  rw [bal _ fit.1,sub_eq_zero] at e
  rw [neverFit h m hc ht hn mem ok]
  change applyRow p y t - applyRow p y j -
    (applyRow (D.never w) y t - applyRow (D.never w) y j) =
    ∑ i, p i * (trend y j t i - f i)
  simp only [mul_sub,sum_sub_distrib,← e,trend,applyRow]

theorem doublyRobustGap (h : F.Optimal y) (m : D.Anchor) {j t : ℕ} (hc : j+1 < D.N)
    (ht : t ≠ j) (hn : t < D.N) (mem : ∃ i, D.g i = j+1)
    (ok : D.overlap (share D.g (j+1)) (fun a => decide (a = D.N)))
    {f : I → ℝ} (fit : D.controlOLS (trend y j t) f) (odds : I → ℝ) :
    applyRow (share D.g (j+1)) F.d t - dr (share D.g (j+1)) odds (trend y j t) f =
      ∑ i, odds i*(trend y j t i - f i) := by
  rw [regressionCell h m hc ht hn mem ok fit, dr, sub_sub_cancel]

theorem affineOdds {z f w : I → ℝ} (fit : D.controlOLS z f) (p : I → ℝ)
    (hw : Affine D.x w) :
    dr p (D.never w) z f = ∑ i, p i * (z i - f i) := by
  rw [dr,fit.2 w hw,sub_zero]

theorem cellAverage (D : Design I) (c : ℕ) (z : I → ℝ) :
    (∑ i, share D.g c i * z i) = average (pool D.g (fun j => decide (j = c))) z := by
  simp only [share,only,ite_mul,zero_mul,one_div,← sum_filter]
  rw [← mul_sum,inv_mul_eq_div]
  rfl

/-- For a static covariate, centering a cell's slope at its cohort
mean leaves its intercept equal to the average contrast. -/
theorem centeredCell (D : Design I) (c : ℕ) (mem : ∃ i, D.g i = c) (a b : ℝ) :
    let p := share D.g c
    (∑ i, p i * (a + b*(D.x i - ∑ k, p k*D.x k))) = a := by
  intro p
  have mass : ∑ i, p i = 1 := shareMass mem
  simp only [mul_add,mul_left_comm _ b,mul_sub,sum_add_distrib,← mul_sum,sum_sub_distrib,
    ← sum_mul,mass]
  ring

end Design

end
end CausalEconometrics.ETWFE
