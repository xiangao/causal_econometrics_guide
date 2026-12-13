import ProfileInference.WeightedFit

open Filter
open scoped Topology
namespace CausalEconometrics.IPWRA
open Regression ProfileInference
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {e : I → (I → ℝ) → ℝ} {z : I → J → ℝ} {x : I → K → ℝ}
    {a y p v d : I → ℝ}

def prediction (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  predictor x (fit e x a y p)

def dWeight (e : I → (I → ℝ) → ℝ) (a p v d : I → ℝ) (i : I) :=
  (v i - p i * (1 - e i p) * d i) * a i / e i p

def Changes (e : I → (I → ℝ) → ℝ) (p v d : I → ℝ) :=
  ∀ i, HasDerivAt (fun t => e i (line p v t)) (e i p * (1-e i p) * d i) 0

theorem Arm.dWeightEq (h : Arm e x a p) (change : Changes e p v d) (i : I) :
    HasDerivAt (fun t => weight e a (line p v t) i) (dWeight e a p v d i) 0 := by
  have hi : e i (line p v 0) ≠ 0 := by rw [atZero]; exact h.nonzero i
  have deriv := ((hasDerivAt_pi.mp (lineDeriv p v) i).mul_const (a i)).fun_div (change i) hi
  rw [atZero] at deriv
  convert! deriv using 1
  unfold dWeight
  have pos := h.nonzero i
  field_simp

theorem Arm.dPrediction (h : Arm e x a p) (y v : I → ℝ) (i : I) :
    HasDerivAt (fun t => prediction e x a y (line p v t) i)
      (predictor x (fderiv ℝ (fit e x a y) p v) i) 0 := by
  apply HasDerivAt.fun_sum
  intro j _
  exact (hasDerivAt_pi.mp (direction (h.smoothFit y) v) j).mul_const _

/-- Differentiate the weighted normal equations, including the change
of inverse probability weights at fixed row frequencies. -/
theorem Arm.dFit (h : Arm e x a p) (y : I → ℝ) (change : Changes e p v d) :
    gram x (weight e a p) (fderiv ℝ (fit e x a y) p v) =
      columns x (fun i => dWeight e a p v d i * (y i - prediction e x a y p i)) := by
  let b := fderiv ℝ (fit e x a y) p v
  let r := fun i => y i - prediction e x a y p i
  rw [gramApply]
  funext j
  let f := fun t => columns x (fun i => weight e a (line p v t) i *
    (y i - prediction e x a y (line p v t) i)) j
  have df : HasDerivAt f (∑ i, x i j * (dWeight e a p v d i * r i +
      weight e a p i * (-predictor x b i))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hrow := ((h.dWeightEq change i).fun_mul
      ((h.dPrediction y v i).const_sub (y i))).const_mul (x i j)
    rw [atZero] at hrow
    exact hrow
  have eq : f =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    have lim := (lineDeriv p v).continuousAt.tendsto
    rw [atZero] at lim
    filter_upwards [lim.eventually (h.normal y)] with t ht
    exact congrFun ht j
  have zero := df.unique ((hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq eq)
  simp only [mul_neg,← sub_eq_add_neg,mul_sub,Finset.sum_sub_distrib] at zero
  exact (sub_eq_zero.mp zero).symm

theorem pairing (x : I → K → ℝ) (u : I → ℝ) (b : K → ℝ) :
    ∑ i, u i * predictor x b i = ∑ j, b j * columns x u j := by
  simp only [columns,predictor,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Solve once with the desired averaging weights for all directions. -/
theorem exchange {w u r : I → ℝ} {b c : K → ℝ} (hb : gram x w b = columns x u)
    (hc : gram x w c = columns x r) :
    ∑ i, u i * predictor x c i = ∑ i, r i * predictor x b i := by
  rw [pairing,pairing,← hb,← hc,gramApply,gramApply,← pairing,← pairing]
  exact Finset.sum_congr rfl fun _ _ => by ring

def targetWeight (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a p : I → ℝ) :=
  predictor x ((gram x (weight e a p)).inverse (columns x p))

def correction (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  targetWeight e x a p i * (a i / e i p) * (y i - prediction e x a y p i)

theorem Arm.dMean (h : Arm e x a p) (y : I → ℝ) (change : Changes e p v d) :
    fderiv ℝ (mean e x a y) p v =
      ∑ i, (v i * prediction e x a y p i +
        (v i - p i * (1 - e i p) * d i) * correction e x a y p i) := by
  have deriv : HasDerivAt (fun t => mean e x a y (line p v t))
      (∑ i, (v i * prediction e x a y p i +
        p i * predictor x (fderiv ℝ (fit e x a y) p v) i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hr := (hasDerivAt_pi.mp (lineDeriv p v) i).fun_mul (h.dPrediction y v i)
    rw [atZero] at hr
    exact hr
  have solve : gram x (weight e a p) ((gram x (weight e a p)).inverse (columns x p)) =
      columns x p := (h.full.inverse_apply_eq.mp rfl).symm
  rw [(direction (h.smoothMean y) v).unique deriv,Finset.sum_add_distrib,
    exchange solve (h.dFit y change),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold correction targetWeight dWeight
  ring

end
end CausalEconometrics.IPWRA
