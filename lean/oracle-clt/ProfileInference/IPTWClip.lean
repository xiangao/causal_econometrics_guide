import ProfileInference.IPTWQuantile

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

open Influence

def clip (u x : ℝ) := exp (min u x)

theorem clipBound {u v K : ℝ} (hu : u ≤ K) (hv : v ≤ K) (x y : ℝ) :
    |clip u x - clip v y| ≤ exp K * (|u-v| + |x-y|) := by
  have one (s t z : ℝ) (h : s ≤ K) (hz : 0 ≤ z) (e : s-t ≤ z) :
      exp s - exp t ≤ exp K*z := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp (t-s)) (exp_pos s).le
    rw [exp_sub,div_mul_cancel₀ _ (exp_pos _).ne'] at a
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) hz)
    nlinarith [mul_le_mul_of_nonneg_left e (exp_pos s).le]
  have m : |min u x - min v y| ≤ |u-v| + |x-y| := by
    have p := abs_le.mp (le_refl |u-v|)
    have q := abs_le.mp (le_refl |x-y|)
    rw [abs_le]
    simp only [min_def]
    split_ifs <;> constructor <;> linarith [abs_nonneg (u-v), abs_nonneg (x-y)]
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact one _ _ _ ((min_le_left _ _).trans hv) (by positivity) (by linarith [(abs_le.mp m).1])
  exact one _ _ _ ((min_le_left _ _).trans hu) (by positivity) (abs_le.mp m).2

def weighted (n : ℕ) (z x : ℕ → ℝ) (u : ℝ) :=
  scoreMean n (fun i => z i * clip u (x i))

def loss (n : ℕ) (z x y : ℕ → ℝ) :=
  scoreMean n (fun i => |z i| * |x i-y i|)

theorem perturb {u v K : ℝ} (hu : u ≤ K) (hv : v ≤ K) (n : ℕ) (z x y : ℕ → ℝ) :
    |weighted n z x u - weighted n z y v| ≤
      exp K * (scoreMean n (fun i => |z i|) * |u-v| + loss n z x y) := by
  have a (i : ℕ) : |z i * clip u (x i) - z i * clip v (y i)| ≤
      exp K * (|z i| * |u-v| + |z i| * |x i-y i|) := by
    rw [← mul_sub,abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (clipBound hu hv _ _) (abs_nonneg _))
    exact le_of_eq (by ring)
  unfold weighted loss scoreMean
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  apply le_trans (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i _ => a i))) (Nat.cast_nonneg _))
  rw [← mul_sum,sum_add_distrib,← sum_mul]
  exact le_of_eq (by ring)

end
end CausalEconometrics.IPTW
