import ProfileInference.QMLIdentify

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

namespace Four

/-- With baseline variance one and intercept slope 3/5, the common-prior
fit at the true r can absorb the extra marginal variance in the intercept. -/
def pooled (i j : Fin 4) := V i j + loading i * loading j + (3/5:ℝ)^2
def column : Row := ![1025/4042,1025/4042,325/4042,225/2021]

theorem columnSolve (i : Fin 4) :
    ∑ j, pooled i j * column j = 1 := by
  fin_cases i <;> norm_num [pooled,V,loading,column,Fin.sum_univ_succ]

/-- K is the precision of the unconditioned residuals. The additional
component in the derivative is proportional to K times the ones vector. -/
theorem rowTotal (K : Gram (Fin 4))
    (hk : ∀ i j, ∑ k, K i k * pooled k j = if i = j then 1 else 0)
    (i : Fin 4) : ∑ j, K i j = column i := by
  calc
    _ = ∑ j, ∑ k, K i j * (pooled j k * column k) := by
      simp only [← mul_sum,columnSolve,mul_one]
    _ = _ := by
      rw [sum_comm]
      simp only [← mul_assoc,← sum_mul,hk]
      simp

/-- Cross moment E[Y_{t−1} e_j] after removing the true mean function
except for the omitted dependence on Y₀. Preceding residuals enter through
a strictly lower triangular map A. -/
def lagMoment (A : Gram (Fin 4)) (t j : Fin 4) :=
  (2/5:ℝ)^t.val * (3/5) + ∑ k, A t k * pooled j k

theorem rowScore (K A : Gram (Fin 4))
    (hk : ∀ i j, ∑ k, K i k * pooled k j = if i = j then 1 else 0)
    (ha : ∀ t, A t t = 0) (t : Fin 4) :
    ∑ j, K t j * lagMoment A t j = (2/5:ℝ)^t.val * (3/5) * column t := by
  simp only [lagMoment,mul_add,sum_add_distrib,← sum_mul,rowTotal K hk]
  rw [mul_comm (column t)]
  refine add_eq_left.mpr ?_
  simp only [mul_sum]
  rw [sum_comm]
  have h (k : Fin 4) : ∑ j, K t j * (A t k * pooled j k) =
      A t k * (if t = k then 1 else 0) := by
    rw [← hk,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp [h,ha]

theorem negativeSlope (K A : Gram (Fin 4))
    (hk : ∀ i j, ∑ k, K i k * pooled k j = if i = j then 1 else 0)
    (ha : ∀ t, A t t = 0) :
    -2 * (∑ t, ∑ j, K t j * lagMoment A t j) = -22737/50525 := by
  simp_rw [rowScore K A hk ha]
  norm_num [column,Fin.sum_univ_succ]

end Four

end
end CausalEconometrics.EventQML
