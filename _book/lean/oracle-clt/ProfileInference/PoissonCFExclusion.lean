import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

/-- Nine equally likely cells. The structural index and both omitted
terms are zero. The reduced form is D = Z + V. -/
def level : Fin 3 → ℝ := ![-1,0,1]
def count : Fin 3 → Fin 3 → ℝ := ![![1,2,0],![0,1,2],![2,0,1]]
def treat (i j : Fin 3) := level i + level j

theorem validCounts (i j : Fin 3) :
    count i j = 0 ∨ count i j = 1 ∨ count i j = 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [count]

theorem reduced (i : Fin 3) :
    (∑ j, treat i j)/3 = level i ∧ (∑ j, (treat i j - level i)^2)/3 = 2/3 := by
  norm_num [Fin.sum_univ_three,treat,level]
  ring

theorem separate (i : Fin 3) :
    (∑ j, count i j)/3 = 1 ∧ (∑ j, count j i)/3 = 1 := by
  fin_cases i <;> norm_num [Fin.sum_univ_three,count]

/-- Equation 1 in test-function form, for every function of treatment. -/
theorem structural (f : ℝ → ℝ) :
    ∑ i, ∑ j, (count i j - Real.exp 0) * f (treat i j) = 0 := by
  norm_num [Fin.sum_univ_three,count,treat,level]
  ring

/-- An observable test function contradicts the claimed conditional mean
even after dropping Z from the conditioning set in Equation 4. -/
theorem excluded :
    (∑ i, ∑ j, (count i j - Real.exp 0) * treat i j * level j ^ 2) ≠ 0 := by
  norm_num [Fin.sum_univ_three,count,treat,level]

theorem independentErrors (f g : ℝ → ℝ) :
    (∑ i, ∑ j, f (level i)*g (level j))/9 =
      ((∑ i, f (level i))/3) * ((∑ j, g (level j))/3) := by
  simp_rw [← mul_sum,← sum_mul]
  ring

end
end CausalEconometrics.PoissonCF
