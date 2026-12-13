import ProfileInference.AugmentedFit

open Filter
open scoped Topology
namespace CausalEconometrics.AIPW
open Regression
open ProfileInference (predictor)
open IPWRA (adjust transposeLogit)
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {e : I → (I → ℝ) → ℝ} {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ}

def gradient (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  sensitivity (fittedProb z a) x a y p i +
    sensitivity (Regression.control z a) x (1-a) y p i

def logitTerm (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  (a i - fittedProb z a i p) * predictor z (adjust z a p (gradient z x a y p)) i

def slope (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  summand z x a y p i +
    outcomeTerm (fittedProb z a) x a y p i -
    outcomeTerm (Regression.control z a) x (1-a) y p i - logitTerm z x a y p i

def influence (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  slope z x a y p i - effect z x a y p

/-- The signs of the two inverse probability derivatives are opposite
before subtracting the control arm. Their contributions to g add. -/
theorem Model.derivative (h : Model z x a p) (y v : I → ℝ) :
    fderiv ℝ (effect z x a y) p v = ∑ i, v i * slope z x a y p i := by
  have l := h.toDesign.toLogistic
  have first := h.firstArm.dMean y (v := v) (d := shift z a p v) (l.change v)
  have second := h.secondArm.dMean y (v := v) (d := -shift z a p v) (l.controlChange v)
  have df := (h.firstArm.smoothMean y).differentiableAt one_ne_zero
  have dg := (h.secondArm.smoothMean y).differentiableAt one_ne_zero
  have split : fderiv ℝ (effect z x a y) p =
      fderiv ℝ (mean (fittedProb z a) x a y) p -
      fderiv ℝ (mean (Regression.control z a) x (1-a) y) p := (df.hasFDerivAt.sub dg.hasFDerivAt).fderiv
  rw [split,sub_apply,first,second,← Finset.sum_sub_distrib]
  let g := gradient z x a y p
  have zero := sub_eq_zero.mpr (transposeLogit l v g)
  rw [← add_zero (∑ i, (_ - _)),← zero,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [slope,summand,logitTerm,Pi.neg_apply,g,gradient]
  ring

theorem Arm.outcomeCentered (h : Arm e x a p) (y : I → ℝ) :
    ∑ i, p i * outcomeTerm e x a y p i = 0 := by
  refine Eq.trans ?_ (orthogonal (h.ols.normal y).self_of_nhds (directionOLS e x a p))
  apply Finset.sum_congr rfl
  intro i _
  simp only [outcomeTerm,IPWRA.prediction,IPWRA.weight,unitWeight,div_one]
  ring

theorem Model.logitCentered (h : Model z x a p) (y : I → ℝ) :
    ∑ i, p i * logitTerm z x a y p i = 0 := by
  have eq := orthogonal (h.toDesign.toLogistic.localFit.2.self_of_nhds)
    (adjust z a p (gradient z x a y p))
  rw [← neg_zero,← eq,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold logitTerm fittedProb
  ring

theorem Model.center (h : Model z x a p) (y : I → ℝ) :
    ∑ i, p i * slope z x a y p i = effect z x a y p := by
  simp only [slope,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    h.firstArm.outcomeCentered y,h.secondArm.outcomeCentered y,h.logitCentered y,
    sub_zero,add_zero,average]

theorem Model.contamination [DecidableEq I] (h : Model z x a p) (y : I → ℝ) (i : I) :
    fderiv ℝ (effect z x a y) p (Pi.single i 1 - p) = influence z x a y p i := by
  rw [map_sub,h.derivative,h.derivative,h.center]
  simp [influence,Pi.single_apply,ite_mul]

def fullVariance (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * (influence z x a y p i)^2

def rawVariance (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * (summand z x a y p i - effect z x a y p)^2

theorem Model.rawContinuous (h : Model z x a p) (y : I → ℝ) :
    ContinuousAt (rawVariance z x a y) p := by
  suffices sm : ContDiffAt ℝ 1 (rawVariance z x a y) p from sm.continuousAt
  have row (i) : ContDiffAt ℝ 1 (fun q => summand z x a y q i) p :=
    (h.firstArm.smoothRow y i).sub (h.secondArm.smoothRow y i)
  exact ContDiffAt.sum fun i _ => (contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul
    (((row i).sub (h.smoothEffect y)).pow 2)

theorem Model.varianceEq [LinearOrder I] (h : Model z x a p) (y : I → ℝ) :
    fullVariance z x a y =ᶠ[𝓝 p] Bootstrap.deltaVariance (effect z x a y) := by
  filter_upwards [h.near] with q hq
  exact Finset.sum_congr rfl fun i _ => by rw [hq.contamination]

end
end CausalEconometrics.AIPW
