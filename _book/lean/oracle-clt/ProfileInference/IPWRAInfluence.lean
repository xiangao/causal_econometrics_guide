import ProfileInference.WeightedDerivative

namespace CausalEconometrics.IPWRA
open Regression
open ProfileInference (predictor prob)
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {e : I → (I → ℝ) → ℝ} {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ}

def gradient (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  p i * ((1 - fittedProb z a i p) * correction (fittedProb z a) x a y p i +
    (1 - Regression.control z a i p) * correction (Regression.control z a) x (1-a) y p i)

def adjust (z : I → J → ℝ) (a p g : I → ℝ) :=
  (partialScore z a p (logit z a p)).inverse (columns z g)

def slope (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  prediction (fittedProb z a) x a y p i - prediction (Regression.control z a) x (1-a) y p i +
    correction (fittedProb z a) x a y p i - correction (Regression.control z a) x (1-a) y p i -
    (a i - fittedProb z a i p) * predictor z (adjust z a p (gradient z x a y p)) i

def influence (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  slope z x a y p i - effect z x a y p

theorem transposeLogit (h : Logistic z a p) (v g : I → ℝ) :
    ∑ i, g i * shift z a p v i =
      ∑ i, v i * (a i - fittedProb z a i p) * predictor z (adjust z a p g) i := by
  have inv := informationInvertible h.positive h.rank a (logit z a p)
  let w := fun i => p i * (fittedProb z a i p * (1-fittedProb z a i p))
  have eq (b : J → ℝ) : gram z w b = partialScore z a p (logit z a p) b := by
    rw [gramApply,information]
    simp only [w,fittedProb,mul_assoc]
  have first : gram z w (adjust z a p g) = columns z g := by
    rw [eq]
    exact (inv.inverse_apply_eq.mp rfl).symm
  have second := (eq _).trans (h.equations v)
  exact exchange first second

/-- The derivative includes changes to the averaging distribution,
both weighted regressions and the logistic fit, in that order. -/
theorem Model.derivative (h : Model z x a p) (y v : I → ℝ) :
    fderiv ℝ (effect z x a y) p v = ∑ i, v i * slope z x a y p i := by
  have l := h.toDesign.toLogistic
  have first := h.smokers.dMean y (v := v) (d := shift z a p v) (l.change v)
  have second := h.nonsmokers.dMean y (v := v) (d := -shift z a p v) (l.controlChange v)
  have df := (h.smokers.smoothMean y).differentiableAt one_ne_zero
  have dg := (h.nonsmokers.smoothMean y).differentiableAt one_ne_zero
  have split : fderiv ℝ (effect z x a y) p =
      fderiv ℝ (mean (fittedProb z a) x a y) p -
      fderiv ℝ (mean (Regression.control z a) x (1-a) y) p := (df.hasFDerivAt.sub dg.hasFDerivAt).fderiv
  rw [split,sub_apply,first,second,← Finset.sum_sub_distrib]
  let g := gradient z x a y p
  have zero := sub_eq_zero.mpr (transposeLogit l v g)
  rw [← add_zero (∑ i, (_ - _)),← zero,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [slope,Pi.neg_apply,g,gradient]
  ring

theorem Arm.center (h : Arm e x a p) (y : I → ℝ) :
    ∑ i, p i * correction e x a y p i = 0 := by
  refine Eq.trans ?_ (orthogonal (h.normal y).self_of_nhds
    ((gram x (weight e a p)).inverse (columns x p)))
  apply Finset.sum_congr rfl
  intro i _
  unfold correction targetWeight prediction weight
  ring

theorem Model.average (h : Model z x a p) (y : I → ℝ) :
    ∑ i, p i * slope z x a y p i = effect z x a y p := by
  let d := adjust z a p (gradient z x a y p)
  have zero : ∑ i, p i * ((a i - fittedProb z a i p) * predictor z d i) = 0 := by
    have eq := orthogonal (h.toDesign.toLogistic.localFit.2.self_of_nhds) d
    rw [← neg_zero,← eq,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold fittedProb
    ring
  unfold d at zero
  simp only [slope,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    h.smokers.center y,h.nonsmokers.center y,zero,sub_zero,add_zero]
  rfl

theorem Model.contamination [DecidableEq I] (h : Model z x a p) (y : I → ℝ) (i : I) :
    fderiv ℝ (effect z x a y) p (Pi.single i 1 - p) = influence z x a y p i := by
  rw [map_sub,h.derivative,h.derivative,h.average]
  simp [influence,Pi.single_apply,ite_mul]

end
end CausalEconometrics.IPWRA
