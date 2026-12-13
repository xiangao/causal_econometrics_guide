import ProfileInference.QMLOracle
import ProfileInference.QMLCholesky

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

namespace Four

/-- Remove r times lagged Y and the prior mean contribution. The centered
impact is ±1. Independent Gaussians have variance 11/14 for the intercept
and calendar shocks, and 11/28 for the event innovation. -/
abbrev Row := Fin 4 → ℝ
def loading : Row := ![0,0,1,1/2]
def weight : Row := ![-4/11,-4/11,10/11,2/11]
def V (i j : Fin 4) : ℝ :=
  11/14 + (if i = j then 11/14 else 0) + (if i = 3 ∧ j = 3 then 11/28 else 0)
def observations (b α ε : ℝ) (u : Row) : Row :=
  ![α+u 0, α+u 1, α+b+u 2, α+b/2+ε+u 3]

theorem signalLoading : linear weight loading = 1 := by
  norm_num [linear,weight,loading,Fin.sum_univ_succ]

theorem noiseSolve (j : Fin 4) : ∑ i, weight i * V i j = loading j := by
  fin_cases j <;> norm_num [weight,V,loading,Fin.sum_univ_succ]

theorem unitNoise : cross V weight weight = 1 := by
  norm_num [cross,V,weight,Fin.sum_univ_succ]

theorem statistic (b α ε : ℝ) (u : Row) :
    linear weight (observations b α ε u) =
    b + (4*α - 4*u 0 - 4*u 1 + 10*u 2 + 2*u 3 + 2*ε)/11 := by
  norm_num [linear,weight,observations,Fin.sum_univ_succ]
  ring

theorem gaussianGain (j : Fin 4) :
    ∑ i, weight i/2 * (V i j + loading i * loading j) = loading j := by
  fin_cases j <;> norm_num [weight,V,loading,Fin.sum_univ_succ]

/-- Expand the precision quadratic around the two possible means.
u solves Vu=z. The precision solutions for z ± loading are u ± weight. -/
theorem solveShift (z u : Row) (hu : ∀ j, ∑ i, u i * V i j = z j)
    (b : ℝ) (j : Fin 4) :
    ∑ i, (u i - b * weight i) * V i j = z j - b * loading j := by
  simp only [sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hu,noiseSolve]

theorem sufficient (z u : Row) (hu : ∀ j, ∑ i, u i * V i j = z j) (b : ℝ) :
    linear (fun i => u i - b*weight i) (fun i => z i - b*loading i) =
      linear u z - (linear weight z)^2 + (linear weight z - b)^2 := by
  have e : linear u loading = linear weight z := by
    unfold linear
    simp_rw [← noiseSolve,← hu,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show V j i = V i j by simp [V,eq_comm,and_comm]]
    ring
  have h : linear (fun i => u i - b*weight i) (fun i => z i - b*loading i) =
      linear u z - b*linear u loading - b*linear weight z + b^2*linear weight loading := by
    simp only [linear,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h,e,signalLoading]
  ring

end Four

end
end CausalEconometrics.EventQML
