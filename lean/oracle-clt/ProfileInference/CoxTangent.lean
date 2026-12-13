import ProfileInference.CoxRisk

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

theorem supportRow {w v c : ℝ} (p : 0 ≤ w) :
    w*v + w*(1-c) ≤ w*exp v * exp (-c) := by
  rw [mul_assoc,← exp_add]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (v + -c)) p]

theorem supportStrict {w v c : ℝ} (p : 0 < w) (h : v ≠ c) :
    w*v + w*(1-c) < w*exp v * exp (-c) := by
  rw [mul_assoc,← exp_add]
  linarith [mul_lt_mul_of_pos_left (add_one_lt_exp (show v + -c ≠ 0 from sub_ne_zero.mpr h)) p]

theorem ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * exp (-(log b-log a)) = a := by
  rw [neg_sub,exp_sub,exp_log ha,exp_log hb,mul_div_cancel₀ _ hb.ne']

theorem tangent {n : ℕ} {w u v : ℕ → ℝ} (ha : 0 < total n w) (hb : 0 < total n u)
    (p : ∀ i < n, 0 ≤ w i) (k : ∀ i < n, u i = w i * exp (v i)) :
    center n w v ≤ log (total n u) - log (total n w) := by
  let c := log (total n u) - log (total n w)
  have h : moment n w v + total n w*(1-c) ≤ total n u*exp (-c) := by
    unfold moment total
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [k i (mem_range.mp hi)]
    exact supportRow (p i (mem_range.mp hi))
  change _ ≤ (c:ℝ)
  rw [center,div_le_iff₀ ha]
  have j : total n u * exp (-c) = total n w := ratio ha hb
  linarith

end
end CausalEconometrics.Cox
