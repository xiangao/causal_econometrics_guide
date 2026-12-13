import ProfileInference.CoxWave
import ProfileInference.CoxStop

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential
open Complex

open Efficiency
def capital (x : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, jump (x i)
def scale (v : ℝ) : ℂ := ↑(Real.exp (-v/2))

theorem bound (x : ℕ → ℝ) (n : ℕ) :
    ‖capital x n‖ ≤ Real.exp (energy x n / 2) := by
  rw [energy,sum_div,Real.exp_sum]
  exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => jumpNorm _))

theorem identity (x : ℕ → ℝ) (n : ℕ) :
    capital x n * scale (energy x n) = ∏ i ∈ range n, damp (x i) := by
  unfold capital scale energy damp
  rw [← sum_neg_distrib,sum_div,Real.exp_sum,Complex.ofReal_prod,prod_mul_distrib]

theorem approx {x : ℕ → ℝ} {n : ℕ} {B : ℝ} (b : ∀ i < n, |x i| ≤ B) (s : B ≤ 1) :
    ‖wave 1 (∑ i ∈ range n, x i) - capital x n * scale (energy x n)‖ ≤
      4*B*energy x n := by
  rw [identity]
  induction n with
  | zero => simp [energy,wave]
  | succ n ih =>
    have a := ih (fun j h => b j (by omega))
    let y := wave 1 (∑ i ∈ range n, x i)
    let z := ∏ i ∈ range n, damp (x i)
    have e : ‖wave 1 (x n)-damp (x n)‖ ≤ 4*B*(x n)^2 := by
      have l := b n (by omega)
      apply (error (l.trans s)).trans
      nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (x n)),sq_abs (x n),
        congrArg (|x n| * ·) (sq_abs (x n))]
    rw [sum_range_succ,prod_range_succ,waveAdd,energy,sum_range_succ,mul_add]
    rw [show y*wave 1 (x n)-z*damp (x n) =
      (y-z)*damp (x n)+y*(wave 1 (x n)-damp (x n)) by ring]
    apply norm_add_le_of_le
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (contract _)).trans a
    rw [norm_mul,waveNorm,one_mul]
    exact e

end Sequential

end
end CausalEconometrics.Cox
