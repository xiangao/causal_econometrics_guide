import ProfileInference.EntropyJoint

open Filter
open scoped Topology
namespace CausalEconometrics.Entropy.Joint
open Regression
open IPWRA (gram gramApply rowMap)
open ProfileInference (predictor)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] {x : I → J → ℝ} {a p : I → ℝ}

/-- Cross product with D on the left. The columns D describe the
change in weights divided by the current weights. -/
def cross (x D : I → J → ℝ) (u : I → ℝ) : (J → ℝ) →L[ℝ] (J → ℝ) :=
  ∑ i, u i • (rowMap (x i)).smulRight (D i)

theorem crossApply (x D : I → J → ℝ) (u : I → ℝ) (b : J → ℝ) :
    cross x D u b = columns D (fun i => u i * predictor x b i) := by
  funext j
  simp only [cross,rowMap,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,columns,predictor]
  simp only [mul_comm,mul_left_comm]

def lever (x : I → J → ℝ) (t u : I → ℝ) :=
  (gram x u).inverse (columns x t)

def correction (x D : I → J → ℝ) (t u y : I → ℝ) (c : J → ℝ) :=
  (cross D x u).inverse (columns D (fun i =>
    u i * (y i - predictor x c i) * predictor x (lever x t u) i))

/-- WeightIt solves with the balance Jacobian as stored and the transpose
of the outcome cross derivative. Finite differences need not give a symmetric matrix. -/
theorem blockSolve (x D : I → J → ℝ) (t u y : I → ℝ) (c : J → ℝ)
    (rt : (gram x t).IsInvertible) (rc : (gram x u).IsInvertible)
    (rb : (cross D x u).IsInvertible) :
    gram x t (lever x t t) = columns x t ∧ gram x u (lever x t u) = columns x t ∧
    cross D x u (correction x D t u y c) =
      cross x D (fun i => u i * (y i - predictor x c i)) (lever x t u) := by
  refine ⟨rt.self_apply_inverse _,rc.self_apply_inverse _,?_⟩
  rw [correction,rb.self_apply_inverse,crossApply]

/-- One uncentered row of the stacked sandwich, projected onto the
treated mean contrast. The composition term is optional. -/
def influence (full : Bool) (x D : I → J → ℝ) (a y q : I → ℝ) (c : Fit J) (i : I) :=
  let t := treatedMass a q
  let u := controlMass x a q c.1
  let w := (1-a i)*odds x c.1 i
  let d := correction x D t u y c.2.2
  (a i * (y i - predictor x c.2.1 i) * predictor x (lever x t t) i -
    w * (y i - predictor x c.2.2 i) * predictor x (lever x t u) i +
    (w-a i) * predictor x d i +
    if full then a i * (predictor x c.2.1 i - predictor x c.2.2 i - targetMean x a q c)
    else 0) / share a q

def sandwich (full : Bool) (x D : I → J → ℝ) (a y q : I → ℝ) (c : Fit J) :=
  ∑ i, q i * (influence full x D a y q c i)^2

theorem leverOne {t u : I → ℝ} (one : IPWRA.Includes x 1)
    (rank : (gram x u).IsInvertible) (bal : columns x u = columns x t) :
    predictor x (lever x t u) = 1 := by
  obtain ⟨b,hb⟩ := one
  have eq : lever x t u = b := by
    rw [lever,rank.inverse_apply_eq,gramApply,hb]
    simpa using bal.symm
  rwa [eq]

theorem rootLevers (h : Model x a p) :
    let t := treatedMass a p
    let u := controlMass x a p (tilt x a p)
    predictor x (lever x t t) = 1 ∧ predictor x (lever x t u) = 1 := by
  have bal := h.balance (B := tilt x a) rfl
  rw [controlWeight] at bal
  exact ⟨leverOne h.intercept h.first rfl,leverOne h.intercept h.localFit.2.self_of_nhds.2 bal⟩

theorem zeroCorrection (h : Model x a p) (y : I → ℝ) :
    correction x x (treatedMass a p) (controlMass x a p (tilt x a p)) y
      (rootFit x a y p).2.2 = 0 := by
  have eq := ((h.controls h.localFit.1 rfl).fit.normal y).self_of_nhds
  rw [controlWeight] at eq
  unfold correction
  simp only [(rootLevers h).2,Pi.one_apply,mul_one]
  change (cross x x _).inverse (columns x (fun i => controlMass x a p (tilt x a p) i *
    (y i - IPWRA.prediction (divisor x (tilt x a)) x (1-a) y p i))) = 0
  rw [IPWRA.prediction,eq,map_zero]

theorem rootInfluence (h : Model x a p) (y : I → ℝ) (full : Bool) (i : I) :
    influence full x x a y p (rootFit x a y p) i =
      fixedIF x a y p i + if full then mixIF x a y p i else 0 := by
  have zero := zeroCorrection h y
  simp only [rootFit] at zero
  simp only [influence,rootFit,zero,(rootLevers h).1,(rootLevers h).2,Pi.one_apply,
    mul_one,zeroWeight,fixedIF,mixIF,regression,composition,row,gap,m,IPWRA.prediction,
    targetMean,effect,average,id_eq]
  have z : predictor x 0 i = 0 := by simp [predictor]
  rw [z]
  cases full <;> simp [w,add_div]

theorem exactSandwich (h : Model x a p) (y : I → ℝ) (full : Bool) :
    sandwich full x x a y p (rootFit x a y p) = limitVariance full x a y p := by
  cases full <;> simp [sandwich,rootInfluence h,limitVariance,fullVariance,h.sumSquares,fixedVariance]

end
end CausalEconometrics.Entropy.Joint
