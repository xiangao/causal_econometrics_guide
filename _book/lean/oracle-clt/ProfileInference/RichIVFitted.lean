import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

def weight (z : Bool) (p : ℝ) := if z then 1/p else -(1/(1-p))
def mean (n : ℕ) (g : ℕ → ℝ) := (∑ i ∈ range n, g i) / (n:ℝ)
def rms (n : ℕ) (g : ℕ → ℝ) := Real.sqrt (mean n (fun i => (g i)^2))
def weighted (n : ℕ) (z : ℕ → Bool) (p y : ℕ → ℝ) :=
  mean n (fun i => weight (z i) (p i) * y i)

theorem reciprocal {p q c : ℝ} (pos : 0 < c) (a : c ≤ p) (b : c ≤ q) :
    |1/q - 1/p| ≤ |q-p| / c^2 := by
  have ep := pos.trans_le a
  have eq := pos.trans_le b
  rw [show 1/q - 1/p = (p-q)/(q*p) by field_simp,abs_div,abs_sub_comm,
    abs_of_pos (mul_pos eq ep)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos pos)
    (by rw [sq]; exact mul_le_mul b a pos.le eq.le)

theorem weightError (z : Bool) {p q c : ℝ} (pos : 0 < c)
    (a : p ∈ Set.Icc c (1-c)) (b : q ∈ Set.Icc c (1-c)) :
    |weight z q - weight z p| ≤ |q-p| / c^2 := by
  cases z
  · have h := reciprocal (p := 1-p) (q := 1-q) pos (by linarith [a.2]) (by linarith [b.2])
    change |-(1/(1-q)) - -(1/(1-p))| ≤ _
    rw [neg_sub_neg,abs_sub_comm]
    simpa only [sub_sub_sub_cancel_left,abs_sub_comm] using h
  exact reciprocal pos a.1 b.1

theorem bound (n : ℕ) (z : ℕ → Bool) (p q y : ℕ → ℝ)
    {c : ℝ} (pos : 0 < c) (a : ∀ i, p i ∈ Set.Icc c (1-c))
    (b : ∀ i ∈ range n, q i ∈ Set.Icc c (1-c)) :
    |weighted n z q y - weighted n z p y| ≤ rms n (q-p) * rms n y / c^2 := by
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (range n)
    (fun i => |(q-p) i|) (fun i => |y i|)
  simp only [sq_abs] at cs
  unfold weighted mean rms
  simp only [mean,Real.sqrt_div' _ (Nat.cast_nonneg n),div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ (n:ℝ)),div_right_comm _ (n:ℝ) (c^2)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (div_le_div_of_nonneg_right cs (sq_nonneg c)))
  rw [sum_div]
  apply sum_le_sum
  intro i hi
  rw [← sub_mul,abs_mul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (weightError (z i) pos (a i) (b i hi)) (abs_nonneg _)

theorem plugIn (z : ℕ → Bool) (p y : ℕ → ℝ) (q : ℕ → ℕ → ℝ)
    {c μ s : ℝ} (pos : 0 < c) (a : ∀ i, p i ∈ Set.Icc c (1-c))
    (b : ∀ n, ∀ i ∈ range n, q n i ∈ Set.Icc c (1-c))
    (rate : Tendsto (fun n => rms n (q n-p)) atTop (𝓝 0))
    (second : Tendsto (fun n => mean n (fun i => y i ^ 2)) atTop (𝓝 s))
    (oracle : Tendsto (fun n => weighted n z p y) atTop (𝓝 μ)) :
    Tendsto (fun n => weighted n z (q n) y) atTop (𝓝 μ) := by
  have v : Tendsto (fun n => rms n y) atTop (𝓝 (Real.sqrt s)) := second.sqrt
  have t := (rate.mul v).div_const (c^2)
  rw [zero_mul,zero_div] at t
  have diff : Tendsto (fun n => weighted n z (q n) y - weighted n z p y) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
        (fun _ => abs_nonneg _) (fun n => bound n z p (q n) y pos a (b n)))
  simpa only [sub_add_cancel,zero_add] using diff.add oracle

end
end CausalEconometrics.RichIV
