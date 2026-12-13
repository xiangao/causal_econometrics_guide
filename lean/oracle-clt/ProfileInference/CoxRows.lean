import ProfileInference.CoxInterval
import ProfileInference.KMPerturb

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
/-- Uniform approximation on the observed rows of each sample. -/
def Near (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ i < n, |a n i-b i| ≤ ε

namespace Near
variable {a c : ℕ → ℕ → ℝ} {b d : ℕ → ℝ}

theorem sub (h : Near a b) (g : Near c d) :
    Near (fun n i => a n i-c n i) (fun i => b i-d i) := by
  intro ε e
  filter_upwards [h _ (half_pos e),g _ (half_pos e)] with n v w
  intro i p
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (v i p),abs_le.mp (w i p)]

theorem mul (h : Near a b) (g : Near c d) {M N : ℝ}
    (u : ∀ i, |b i| ≤ M) (v : ∀ i, |d i| ≤ N) :
    Near (fun n i => a n i*c n i) (fun i => b i*d i) := by
  intro ε e
  have m := (abs_nonneg _).trans (u 0)
  have l := (abs_nonneg _).trans (v 0)
  let t := ε/(M+N+1)
  have p : 0 < t := by unfold t; positivity
  filter_upwards [h _ p,g _ p,g _ one_pos] with n x y z
  intro i a'
  have k := (abs_sub_le_iff.mp (z i a'))
  have w : |c n i| ≤ N+1 := by rw [abs_le];constructor <;> linarith [abs_le.mp (v i)]
  rw [show a n i*c n i-b i*d i = (a n i-b i)*c n i + b i*(c n i-d i) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (x i a') w (abs_nonneg _) p.le)
    (mul_le_mul (u i) (y i a') (abs_nonneg _) m)).trans
      (by unfold t; field_simp; exact le_of_eq (by ring))

theorem gate (h : Near a b) (δ : ℕ → Bool) :
    Near (fun n i => if δ i then a n i else 0) (fun i => if δ i then b i else 0) := by
  intro ε e
  filter_upwards [h ε e] with n l
  intro i k
  split
  · exact l i k
  simpa using e.le

theorem average (h : Near a b) {v : ℝ} (l : Tendsto (fun n => scoreMean n b) atTop (𝓝 v)) :
    Tendsto (fun n => scoreMean n (a n)) atTop (𝓝 v) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [h _ (half_pos e),Metric.tendsto_nhds.mp l _ (half_pos e),
    eventually_gt_atTop (0:ℕ)] with n f k p
  apply (dist_triangle _ (scoreMean n b) _).trans_lt
  have g : dist (scoreMean n (a n)) (scoreMean n b) ≤ ε/2 := by
    rw [Real.dist_eq]
    apply (KM.meanBound _ _ _).trans
    unfold KM.deviation scoreMean
    apply (div_le_div_of_nonneg_right (sum_le_sum (s := range n) (fun i hi =>
      f i (mem_range.mp hi))) (Nat.cast_nonneg _)).trans
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  linarith

end Near

end
end CausalEconometrics.Cox
