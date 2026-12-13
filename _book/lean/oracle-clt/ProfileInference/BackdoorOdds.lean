import ProfileInference.BackdoorTransfer

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real

theorem expAbove (x : ℝ) : exp x - 1 ≤ exp x * x := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  linarith

theorem expChange (x : ℝ) : |exp x - 1| ≤ exp |x| * |x| := by
  have h : 1 ≤ exp |x| := one_le_exp (abs_nonneg x)
  rw [abs_le]
  constructor
  · nlinarith [add_one_le_exp x,neg_le_abs x,
      mul_le_mul_of_nonneg_right h (abs_nonneg x)]
  · exact (expAbove x).trans ((le_abs_self _).trans (by
      rw [abs_mul,abs_of_pos (exp_pos x)]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_abs_self x)) (abs_nonneg _)))

theorem expSecond (x : ℝ) : |exp x - 1 - x| ≤ exp |x| * x^2 := by
  rw [abs_of_nonneg (by linarith [add_one_le_exp x] : 0 ≤ exp x - 1 - x)]
  calc
    _ ≤ (exp x - 1) * x := by linarith [expAbove x]
    _ ≤ |(exp x - 1) * x| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul,← sq_abs x,pow_two,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (expChange x) (abs_nonneg x)

theorem oddsBound {q t c e d L : ℝ} (dt : |t| ≤ d * L) (dc : |c| ≤ d * L)
    (p : 0 ≤ L) (hd : d ≤ 1) :
    |exp q * ((exp t - 1 - t) * e - (exp t - 1) * c)| ≤
      d^2 * (exp q * exp L * L^2 * (|e|+1)) := by
  have tL : |t| ≤ L := dt.trans (mul_le_of_le_one_left p hd)
  have a := exp_le_exp.mpr tL
  have b : |exp t - 1 - t| ≤ exp L * (d*L)^2 := by
    apply (expSecond t).trans
    rw [← sq_abs t]
    exact mul_le_mul a (pow_le_pow_left₀ (abs_nonneg _) dt 2) (sq_nonneg _) (exp_pos _).le
  have m : |exp t - 1| ≤ exp L * (d*L) :=
    (expChange t).trans (mul_le_mul a dt (abs_nonneg _) (exp_pos _).le)
  rw [abs_mul,abs_of_pos (exp_pos q)]
  calc
    _ ≤ exp q * (exp L * (d*L)^2 * |e| + exp L * (d*L) * (d*L)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos q).le
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right b (abs_nonneg _))
        (mul_le_mul m dc (abs_nonneg _) ((abs_nonneg _).trans m))
    _ = _ := by ring

end
end CausalEconometrics.Backdoor
