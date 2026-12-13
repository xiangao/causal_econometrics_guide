import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

variable {K : Type} [Fintype K] (w a b : K → ℝ)

/-- Nonnegative diagonal weights. The variable q must be positive
for a finite treatment slope. -/
def loss (q : ℝ) := ∑ j, w j * (a j + q*b j)^2
def mass (w b : K → ℝ) := ∑ j, w j * b j^2
def crossTerm := ∑ j, w j * a j * b j
def root := -crossTerm w a b / mass w b

theorem expand (q t : ℝ) :
    loss w a b q - loss w a b t =
    (q-t) * (2 * crossTerm w a b + (q+t)*mass w b) := by
  unfold loss crossTerm mass
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem rank (hw : ∀ j, 0 ≤ w j) :
    0 < mass w b ↔ ∃ j, 0 < w j ∧ b j ≠ 0 := by
  have p (j : K) : 0 ≤ w j * b j^2 := mul_nonneg (hw j) (sq_nonneg _)
  constructor
  · intro h
    by_contra! e
    have z : mass w b = 0 := by
      apply sum_eq_zero
      intro j _
      rcases (hw j).eq_or_lt with t|t
      · rw [← t,zero_mul]
      · simp [e j t]
    exact h.ne z.symm
  · rintro ⟨j,t,h⟩
    exact sum_pos' (fun k _ => p k) ⟨j,mem_univ _,mul_pos t (sq_pos_of_ne_zero h)⟩

theorem square (pos : 0 < mass w b) (q : ℝ) :
    loss w a b q - loss w a b (root w a b) =
      mass w b * (q-root w a b)^2 := by
  rw [expand,root]
  field_simp
  ring

theorem minimum (pos : 0 < mass w b) (feas : 0 < root w a b) (t : ℝ) :
    let s := -log (root w a b)
    loss w a b (exp (-s)) ≤ loss w a b (exp (-t)) ∧
    (loss w a b (exp (-s)) = loss w a b (exp (-t)) ↔ s = t) := by
  dsimp only
  rw [neg_neg,exp_log feas]
  have k := square w a b pos (exp (-t))
  refine ⟨sub_nonneg.mp (k.symm ▸ mul_nonneg pos.le (sq_nonneg _)),?_⟩
  rw [eq_comm,← sub_eq_zero,k,mul_eq_zero,or_iff_right pos.ne',sq_eq_zero_iff,
    sub_eq_zero,← neg_inj (a := -log (root w a b)),neg_neg,eq_comm (a := log _)]
  conv_rhs => rw [← exp_injective.eq_iff,exp_log feas]

theorem boundary (pos : 0 < mass w b) (fail : root w a b ≤ 0) (t u : ℝ) (lt : t < u) :
    loss w a b (exp (-u)) < loss w a b (exp (-t)) := by
  have h := exp_lt_exp.mpr (neg_lt_neg lt)
  have h' := sub_pos.mpr (fail.trans_lt (exp_pos (-u)))
  have f := mul_pos pos (mul_pos (sub_pos.mpr h)
    (add_pos h' (sub_pos.mpr (fail.trans_lt (exp_pos (-t))))))
  nlinarith only [f,square w a b pos (exp (-u)),square w a b pos (exp (-t))]

theorem identify (pos : 0 < mass w b) (t : ℝ) (moment : ∀ j, a j + exp (-t)*b j = 0) :
    root w a b = exp (-t) := by
  rw [root,div_eq_iff pos.ne',neg_eq_iff_add_eq_zero]
  unfold crossTerm mass
  rw [mul_sum,← sum_add_distrib]
  exact sum_eq_zero fun j _ => by
    rw [show a j = -(exp (-t)*b j) by linarith [moment j]]
    ring

theorem flat (hw : ∀ j, 0 ≤ w j) (zero : mass w b = 0) (q t : ℝ) :
    loss w a b q = loss w a b t := by
  have h : ¬ ∃ j, 0 < w j ∧ b j ≠ 0 := by rw [← rank w b hw,zero]; simp
  push Not at h
  refine sum_congr rfl fun j _ => ?_
  rcases (hw j).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  · simp [h j e]

end
end CausalEconometrics.CountIV
