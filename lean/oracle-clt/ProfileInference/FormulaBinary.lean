import ProfileInference.FormulaCells

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Formula
noncomputable section

def policy : Fin 4 → ℝ := ![1/2, 1, 138/100, 2]

def eligible (v : ℝ) (g : Fin 4) : ℝ := if v < policy g then 1 else 0

theorem groups (v : ℝ) : avg (eligible v) =
    if v < 1/2 then 1 else if v < 1 then 3/4 else
    if v < 138/100 then 1/2 else if v < 2 then 1/4 else 0 := by
  rw [avg,Fin.sum_univ_four]
  norm_num [avg,Fin.sum_univ_four,eligible,policy]
  split_ifs <;> norm_num <;> linarith

theorem eligibilityWeight (v : ℝ) :
    weight (eligible v) (eligible v) = avg (eligible v)*(1-avg (eligible v)) := by
  exact binary fun g => by unfold eligible; split <;> simp

theorem meanPolicy : avg policy = 122/100 ∧
    avg (eligible (12/10)) = 1/2 ∧ (12/10 : ℝ) < avg policy := by
  rw [groups]
  norm_num [groups,avg,Fin.sum_univ_four,policy]

variable {I : Type} [Fintype I]

theorem increasing (v : ℝ) : Monotone (eligible v) := by
  have h : Monotone policy := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [policy] at *
  intro i j hij
  unfold eligible
  split_ifs with a b <;> norm_num
  exact (b (lt_of_lt_of_le a (h hij))).elim

theorem nationalWeight (v : I → ℝ) (i : I) :
    0 ≤ weight (national (fun j => eligible (v j))) (eligible (v i)) := by
  let z := national (fun j => eligible (v j))
  have hz : Monotone z := fun _ _ h => div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => increasing (v j) h) (by positivity)
  have m1 : z 0 ≤ z 1 := hz (by decide : (0 : Fin 4) ≤ 1)
  have m2 : z 1 ≤ z 2 := hz (by decide : (1 : Fin 4) ≤ 2)
  have m3 : z 2 ≤ z 3 := hz (by decide : (2 : Fin 4) ≤ 3)
  change 0 ≤ weight z (eligible (v i))
  norm_num [weight,avg,Fin.sum_univ_four,eligible,policy]
  split_ifs <;> linarith

def twoGroups (a b : ℝ) := (80*a+20*b)/100

theorem opening :
    twoGroups 11 1 - twoGroups 0 10 = 7 ∧
    (80*(1-4/5)*11+20*(-4/5)*10+20*(1-1/5)*1+80*(-1/5)*0 : ℝ) /
      (80*(1-4/5)+20*(1-1/5)) = 1 := by norm_num [twoGroups]

end
end CausalEconometrics.Formula
