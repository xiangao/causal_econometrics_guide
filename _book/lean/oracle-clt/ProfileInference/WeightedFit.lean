import ProfileInference.EndpointDerivative

open Filter
open scoped Topology
namespace CausalEconometrics.IPWRA
open Regression ProfileInference
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def rowMap (v : K → ℝ) : (K → ℝ) →L[ℝ] ℝ :=
  ∑ j, v j • ContinuousLinearMap.proj j

def gram (x : I → K → ℝ) (w : I → ℝ) : (K → ℝ) →L[ℝ] (K → ℝ) :=
  ∑ i, w i • (rowMap (x i)).smulRight (x i)

theorem gramApply (x : I → K → ℝ) (w : I → ℝ) (b : K → ℝ) :
    gram x w b = columns x (fun i => w i * predictor x b i) := by
  funext j
  simp only [gram,rowMap,sum_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,columns,predictor]
  simp only [mul_comm,mul_left_comm]

def weight (e : I → (I → ℝ) → ℝ) (a p : I → ℝ) (i : I) :=
  p i * a i / e i p

def rhs (x : I → K → ℝ) (y w : I → ℝ) :=
  columns x (fun i => w i * y i)

def fit (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  (gram x (weight e a p)).inverse (rhs x y (weight e a p))

def mean (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * predictor x (fit e x a y p) i

def effect (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  mean (fittedProb z a) x a y p - mean (control z a) x (1-a) y p

/-- Smooth nonzero divisors include the unweighted arm regression
with divisor one as well as fitted inverse probability weights. -/
structure Arm (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a p : I → ℝ) : Prop where
  smooth : ∀ i, ContDiffAt ℝ 1 (e i) p
  nonzero : ∀ i, e i p ≠ 0
  full : (gram x (weight e a p)).IsInvertible

structure Model (z : I → J → ℝ) (x : I → K → ℝ) (a p : I → ℝ) : Prop
    extends Design z a p where
  treatedRank : (gram x (weight (fittedProb z a) a p)).IsInvertible
  controlRank : (gram x (weight (control z a) (1-a) p)).IsInvertible

variable {e : I → (I → ℝ) → ℝ} {z : I → J → ℝ} {x : I → K → ℝ} {a y p : I → ℝ}

theorem Model.smokers (h : Model z x a p) : Arm (fittedProb z a) x a p :=
  ⟨h.toDesign.first.smooth,fun i => (h.toDesign.first.interior i).1.ne',h.treatedRank⟩

theorem Model.nonsmokers (h : Model z x a p) : Arm (control z a) x (1-a) p :=
  ⟨h.toDesign.second.smooth,fun i => (h.toDesign.second.interior i).1.ne',h.controlRank⟩

theorem Arm.smoothWeight (h : Arm e x a p) (i : I) :
    ContDiffAt ℝ 1 (fun q => weight e a q i) p :=
  ((contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul contDiffAt_const).fun_div
    (h.smooth i) (h.nonzero i)

theorem Arm.smoothGram (h : Arm e x a p) :
    ContDiffAt ℝ 1 (fun q => gram x (weight e a q)) p :=
  ContDiffAt.sum fun i _ => (h.smoothWeight i).smul contDiffAt_const

theorem Arm.smoothFit (h : Arm e x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (fit e x a y) p := by
  have m : ContDiffAt ℝ 1 (fun q => rhs x y (weight e a q)) p :=
    contDiffAt_pi.mpr fun _ => ContDiffAt.sum fun i _ =>
      contDiffAt_const.mul ((h.smoothWeight i).mul contDiffAt_const)
  exact (h.full.contDiffAt_map_inverse.comp p h.smoothGram).clm_apply m

theorem Arm.smoothMean (h : Arm e x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (mean e x a y) p := by
  apply ContDiffAt.sum
  intro i _
  apply (contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp (h.smoothFit y) j).mul contDiffAt_const

theorem Model.smoothEffect (h : Model z x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (effect z x a y) p :=
  (h.smokers.smoothMean y).sub (h.nonsmokers.smoothMean y)

/-- Weighted least squares on the arm. These are the equations solved
by lm.wfit, including in refits with changed row frequencies. -/
theorem normalIff (full : (gram x (weight e a p)).IsInvertible) (b : K → ℝ) :
    fit e x a y p = b ↔
      columns x (fun i => weight e a p i * (y i - predictor x b i)) = 0 := by
  rw [fit,full.inverse_apply_eq,gramApply,← sub_eq_zero]
  have eq : rhs x y (weight e a p) - columns x (fun i => weight e a p i * predictor x b i) =
      columns x (fun i => weight e a p i * (y i - predictor x b i)) := by
    funext j
    simp only [rhs,columns,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [eq]

theorem Arm.normal (h : Arm e x a p) (y : I → ℝ) :
    ∀ᶠ q in 𝓝 p, columns x (fun i =>
      weight e a q i * (y i - predictor x (fit e x a y q) i)) = 0 := by
  filter_upwards [h.smoothGram.continuousAt.eventually h.full.eventually_nhds] with q full
  exact (normalIff full _).mp rfl

end
end CausalEconometrics.IPWRA
