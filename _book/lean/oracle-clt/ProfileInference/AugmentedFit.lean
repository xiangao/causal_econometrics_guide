import ProfileInference.IPWRA

open Filter
open scoped Topology
namespace CausalEconometrics.AIPW
open Regression
open ProfileInference (predictor)
open IPWRA (gram weight fit prediction Changes exchange)
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- The outcome regression uses only the arm frequencies. There are
no inverse propensity weights in its normal equations. -/
def unitWeight (_ : I) (_ : I → ℝ) : ℝ := 1

def augmented (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  let m := prediction unitWeight x a y p i
  m + a i / e i p * (y i - m)

def mean (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * augmented e x a y p i

def effect (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  mean (fittedProb z a) x a y p - mean (Regression.control z a) x (1-a) y p

def summand (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  augmented (fittedProb z a) x a y p i - augmented (Regression.control z a) x (1-a) y p i

structure Arm (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a p : I → ℝ) : Prop
    extends ArmLaw e a p where
  full : (gram x (weight unitWeight a p)).IsInvertible

structure Model (z : I → J → ℝ) (x : I → K → ℝ) (a p : I → ℝ) : Prop
    extends Design z a p where
  treatedRank : (gram x (weight unitWeight a p)).IsInvertible
  controlRank : (gram x (weight unitWeight (1-a) p)).IsInvertible

variable {e : I → (I → ℝ) → ℝ} {z : I → J → ℝ} {x : I → K → ℝ}
    {a p y v d : I → ℝ}

theorem Model.firstArm (h : Model z x a p) : Arm (fittedProb z a) x a p :=
  ⟨h.toDesign.first,h.treatedRank⟩

theorem Model.secondArm (h : Model z x a p) : Arm (Regression.control z a) x (1-a) p :=
  ⟨h.toDesign.second,h.controlRank⟩

theorem Arm.ols (h : Arm e x a p) : IPWRA.Arm unitWeight x a p :=
  ⟨fun _ => contDiffAt_const,fun _ => one_ne_zero,h.full⟩

theorem Model.near (h : Model z x a p) : ∀ᶠ q in 𝓝 p, Model z x a q := by
  have pos : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (h.positive i))
  filter_upwards [pos,h.toDesign.toLogistic.localFit.2,
    h.firstArm.ols.smoothGram.continuousAt.eventually h.treatedRank.eventually_nhds,
    h.secondArm.ols.smoothGram.continuousAt.eventually h.controlRank.eventually_nhds]
    with q hq eq ht hc
  exact ⟨⟨⟨hq,h.rank,_,eq⟩,h.binary,h.treated,h.untreated⟩,ht,hc⟩

theorem Arm.smoothRow (h : Arm e x a p) (y : I → ℝ) (i : I) :
    ContDiffAt ℝ 1 (fun q => augmented e x a y q i) p := by
  have m : ContDiffAt ℝ 1 (fun q => prediction unitWeight x a y q i) p :=
    ContDiffAt.sum fun j _ => (contDiffAt_pi.mp (h.ols.smoothFit y) j).mul contDiffAt_const
  exact m.add ((contDiffAt_const.fun_div (h.smooth i) (h.interior i).1.ne').mul
    (contDiffAt_const.sub m))

theorem Arm.smoothMean (h : Arm e x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (mean e x a y) p :=
  ContDiffAt.sum fun i _ => (contDiffAt_apply ℝ (fun _ : I => ℝ) i p).mul (h.smoothRow y i)

theorem Model.smoothEffect (h : Model z x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (effect z x a y) p :=
  (h.firstArm.smoothMean y).sub (h.secondArm.smoothMean y)

theorem average (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :
    ∑ i, p i * summand z x a y p i = effect z x a y p := by
  simp only [summand,mul_sub,Finset.sum_sub_distrib,effect,mean]

def imbalance (e : I → (I → ℝ) → ℝ) (a p : I → ℝ) (i : I) :=
  p i * (1 - a i / e i p)

def directionOLS (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a p : I → ℝ) :=
  (gram x (weight unitWeight a p)).inverse (columns x (imbalance e a p))

def outcomeTerm (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  a i * (y i - prediction unitWeight x a y p i) * predictor x (directionOLS e x a p) i

def sensitivity (e : I → (I → ℝ) → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) (i : I) :=
  p i * (1 - e i p) * (a i / e i p) * (y i - prediction unitWeight x a y p i)

theorem Arm.dRow (h : Arm e x a p) (y : I → ℝ) (change : Changes e p v d) (i : I) :
    HasDerivAt (fun t => line p v t i * augmented e x a y (line p v t) i)
      (v i * augmented e x a y p i - sensitivity e x a y p i * d i +
        imbalance e a p i * predictor x (fderiv ℝ (fit unitWeight x a y) p v) i) 0 := by
  have pos := (h.interior i).1.ne'
  have nz : e i (line p v 0) ≠ 0 := by rw [atZero]; exact pos
  have dm := h.ols.dPrediction y v i
  have dw := (hasDerivAt_const (0:ℝ) (a i)).fun_div (change i) nz
  have deriv := (hasDerivAt_pi.mp (lineDeriv p v) i).fun_mul
    (dm.add (dw.fun_mul (dm.const_sub (y i))))
  simp only [Pi.add_apply,atZero] at deriv
  convert! deriv using 1
  simp only [augmented,sensitivity,imbalance]
  field_simp
  ring

theorem Arm.dMean (h : Arm e x a p) (y : I → ℝ) (change : Changes e p v d) :
    fderiv ℝ (mean e x a y) p v =
      ∑ i, (v i * (augmented e x a y p i + outcomeTerm e x a y p i) -
        sensitivity e x a y p i * d i) := by
  have one : Changes unitWeight p v 0 := by
    intro i
    simp only [unitWeight,sub_self,mul_zero,zero_mul]
    exact hasDerivAt_const (0:ℝ) (1:ℝ)
  have solve : gram x (weight unitWeight a p) (directionOLS e x a p) =
      columns x (imbalance e a p) := (h.full.inverse_apply_eq.mp rfl).symm
  have rows := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h.dRow y change i
  rw [(direction (h.smoothMean y) v).unique rows,Finset.sum_add_distrib,
    exchange solve (h.ols.dFit y one),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [IPWRA.dWeight,unitWeight,Pi.zero_apply,outcomeTerm]
  ring

end
end CausalEconometrics.AIPW
