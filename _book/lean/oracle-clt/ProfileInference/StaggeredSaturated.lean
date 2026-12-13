import ProfileInference.StaggeredSupport
import ProfileInference.StaggeredCluster

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

/-! The smallest full-rank comparison. Residuals vanish for every outcome
panel, although the slope varies under a mean-zero shock. -/

namespace TwoByTwo

def D : Design Bool Bool Unit Unit where
  group i := if i then some () else none
  active _ t := t = true
  x i t _ := if i && t then 1 else 0
  clock t := if t then 1 else 0

def post : D.Cell := ⟨((),true),rfl⟩

theorem anchored : D.Anchors false :=
  ⟨⟨false,rfl⟩,false,fun _ => Bool.false_ne_true, by simp⟩

theorem rank : D.CellRank := by
  apply (D.scalarRank).mpr
  intro k
  exact ⟨true,rfl,by simp [D, show k.val.2 = true from k.property]⟩

def delta (y : Bool × Bool → ℝ) :=
  y (true,true) - y (true,false) - y (false,true) + y (false,false)

def params (y : Bool × Bool → ℝ) : D.Params :=
  (fun i => y (i,false), fun t => y (false,t) - y (false,false), 0, fun _ _ => delta y)

theorem saturated (y : Bool × Bool → ℝ) : D.matrix false (params y) = y := by
  funext ⟨i,t⟩
  change D.predict false (params y) (i,t) = _
  cases i <;> cases t <;>
    simp [Design.predict, Design.nuisance, Design.signal, D, params, delta]
  ring

def slope := D.coefficient false post ()

theorem did (y : Bool × Bool → ℝ) : slope y = delta y := by
  have h := D.recovers anchored rank (params y)
  rw [saturated] at h
  exact congrFun (congrFun h post) ()

def residual (y : Bool × Bool → ℝ) := y - D.matrix false (ols (D.matrix false) y)

theorem zeroEstimate (y : Bool × Bool → ℝ) :
    ∑ i, (contribution slope (residual y) i)^2 = 0 := by
  have e := reproduce (D.matrix false) (params y)
  rw [saturated] at e
  simp [residual, e, contribution]

def shock (z : ℝ) (it : Bool × Bool) := if it.1 && it.2 then z else 0

/-- Equal probabilities on the two panels. -/
theorem unitVariance :
    (∀ it, (shock 1 it + shock (-1) it) / 2 = 0) ∧
    (slope (shock 1) + slope (shock (-1))) / 2 = 0 ∧
    ((slope (shock 1))^2 + (slope (shock (-1)))^2) / 2 = 1 := by
  refine ⟨fun it => ?_, ?_⟩
  · unfold shock
    split <;> norm_num
  · norm_num [did, delta, shock]

end TwoByTwo

end
end CausalEconometrics.Staggered
