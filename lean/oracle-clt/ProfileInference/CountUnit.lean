import ProfileInference.CountMargins

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

namespace Unit
variable {I T : Type} [Fintype I] [Fintype T]

/-- Within one cohort the cell indices are unrestricted. Each unit
has its own additional intercept. -/
def cost (y : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) :=
  ∑ i, ∑ t, poisson.loss (y i t) (a i + b t)

def Optimal (y : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) :=
  ∀ u v, cost y a b ≤ cost y u v

variable {y : I → T → ℝ} {a : I → ℝ} {b : T → ℝ}

theorem row (h : Optimal y a b) (i : I) :
    ∑ t, exp (a i + b t) = ∑ t, y i t := by
  classical
  let f := fun w => ∑ t, poisson.loss (y i t) (w + b t)
  have hm : IsMinOn f Set.univ (a i) := by
    intro w _
    have e := h (Function.update a i w) b
    unfold cost at e
    rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ (fun j => ∑ t, poisson.loss (y j t)
        (Function.update a i w j + b t)) (mem_univ i)] at e
    have eq : ∑ j ∈ univ.erase i, ∑ t, poisson.loss (y j t)
          (Function.update a i w j + b t) =
        ∑ j ∈ univ.erase i, ∑ t, poisson.loss (y j t) (a j + b t) :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [eq,add_le_add_iff_left,Function.update_self] at e
    exact e
  have d : HasDerivAt f (∑ t, (exp (a i + b t) - y i t)) (a i) := by
    apply HasDerivAt.fun_sum
    intro t _
    have e := (poisson.slope (y i t) (a i + b t)).comp (a i)
      ((hasDerivAt_id' (a i)).add_const (b t))
    rw [mul_one] at e
    exact e
  have k := (hm.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero d
  rwa [sum_sub_distrib,sub_eq_zero] at k

theorem transpose (y : I → T → ℝ) (a : I → ℝ) (b : T → ℝ) :
    cost (fun t i => y i t) b a = cost y a b := by
  unfold cost
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => by rw [add_comm (b t)]

theorem column (h : Optimal y a b) (t : T) :
    ∑ i, exp (a i + b t) = ∑ i, y i t := by
  have k : Optimal (fun t i => y i t) b a := by
    intro v u
    rw [transpose y a b,transpose y u v]
    exact h u v
  simpa only [add_comm (b t)] using row k t

theorem optimum (r : ∀ i, ∑ t, exp (a i + b t) = ∑ t, y i t)
    (c : ∀ t, ∑ i, exp (a i + b t) = ∑ i, y i t) : Optimal y a b := by
  intro u v
  let e := fun i t => exp (a i + b t) - y i t
  have rows : ∑ i, ∑ t, e i t * (u i-a i) = 0 :=
    sum_eq_zero fun i _ => by rw [← sum_mul]; simp [e,sum_sub_distrib,r]
  have cols : ∑ i, ∑ t, e i t * (v t-b t) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun t _ => by rw [← sum_mul]; simp [e,sum_sub_distrib,c]
  apply sub_nonneg.mp
  rw [← show (∑ i, ∑ t, e i t * (u i-a i)) + (∑ i, ∑ t, e i t * (v t-b t)) = 0 by rw [rows,cols,add_zero]]
  unfold cost
  simp only [← sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro t _
  rw [← mul_add,show u i-a i+(v t-b t) = u i+v t-(a i+b t) by ring]
  exact poisson.tangent _ _ _

theorem profile (h : Optimal y a b) (i : I) (t : T) :
    exp (a i + b t) * (∑ j, ∑ s, y j s) = (∑ s, y i s) * (∑ j, y j t) := by
  simp_rw [← row h,← column h,exp_add,← mul_sum,← sum_mul]
  ring

end Unit

end
end CausalEconometrics.NonlinearDID
