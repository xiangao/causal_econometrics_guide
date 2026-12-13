import ProfileInference.IPTWLimit
import ProfileInference.GFormulaLogit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

open Influence

theorem logBound (x y : ℝ) :
    |log (sigmoid x) - log (sigmoid y)| ≤ |x-y| := by
  have one (a b : ℝ) : log (sigmoid a) - log (sigmoid b) ≤ |a-b| := by
    rw [sigmoid_def,sigmoid_def,log_inv,log_inv,neg_sub_neg]
    have h : 1 + exp (-b) ≤ exp |a-b| * (1 + exp (-a)) := by
      rw [mul_add,mul_one,← exp_add]
      exact add_le_add (one_le_exp (abs_nonneg _)) (exp_le_exp.mpr (by linarith [le_abs_self (a-b)]))
    have t := log_le_log (by positivity) h
    rw [log_mul (by positivity) (by positivity),log_exp] at t
    linarith
  exact abs_sub_le_iff.mpr ⟨one x y,by rw [abs_sub_comm]; exact one y x⟩

variable {I J : Type} [Fintype I] [Fintype J]

/-- Each row of X is oriented toward the action taken. Signs select
the numerator (+1) or denominator (-1). -/
def logSW (s : I → ℝ) (X β : I → J → ℝ) :=
  ∑ t, s t * log (sigmoid (∑ j, X t j * β t j))

theorem fitBound {s : I → ℝ} (sign : ∀ t, |s t| = 1) (X : I → J → ℝ)
    {β γ : I → J → ℝ} {d : ℝ} (diff : ∀ t j, |β t j - γ t j| ≤ d) :
    |logSW s X β - logSW s X γ| ≤ (∑ t, ∑ j, |X t j|) * d := by
  unfold logSW
  rw [← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t _
  rw [← mul_sub,abs_mul,sign,one_mul,sum_mul]
  apply (logBound _ _).trans
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (diff t j) (abs_nonneg _)

theorem fitLoss {s : I → ℝ} (sign : ∀ t, |s t| = 1) (X : ℕ → I → J → ℝ)
    (β : I → J → ℝ) (γ : ℕ → I → J → ℝ) (z : ℕ → ℝ) {d : ℕ → ℝ} {a : ℝ}
    (diff : ∀ n t j, |β t j - γ n t j| ≤ d n) (cons : Tendsto d atTop (𝓝 0))
    (moment : Tendsto (fun n => scoreMean n
      (fun i => |z i| * ∑ t, ∑ j, |X i t j|)) atTop (𝓝 a)) :
    Tendsto (fun n => loss n z (fun i => logSW s (X i) β)
      (fun i => logSW s (X i) (γ n))) atTop (𝓝 0) := by
  have e := moment.mul cons
  rw [mul_zero] at e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
  · intro n
    unfold loss scoreMean
    positivity
  intro n
  unfold loss scoreMean
  dsimp only
  rw [div_mul_eq_mul_div, sum_mul]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (fitBound sign _ (diff n)) (abs_nonneg _)

end
end CausalEconometrics.IPTW
