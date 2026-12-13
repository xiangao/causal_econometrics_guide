import ProfileInference.CoxTail

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
namespace Near
variable {a c : ℕ → ℕ → ℝ} {b d : ℕ → ℝ}

theorem div (h : Near a b) (g : Near c d) {M k : ℝ}
    (u : ∀ i, |b i/d i| ≤ M) (p : 0 < k) (v : ∀ i, k ≤ d i) :
    Near (fun n i => a n i/c n i) (fun i => b i/d i) := by
  intro ε e
  have m := (abs_nonneg _).trans (u 0)
  let t := ε*(k/2)/(1+M)
  have l : 0 < t := by unfold t; positivity
  filter_upwards [h _ l,g _ l,g _ (half_pos p)] with n x y z
  intro i hi
  have w : k/2 ≤ c n i := by linarith [abs_le.mp (z i hi),v i]
  have s := (half_pos p).trans_le w
  have o := p.trans_le (v i)
  rw [div_sub' s.ne',abs_div,abs_of_pos s,div_le_iff₀ s]
  rw [show a n i - c n i * (b i / d i) =
    (a n i-b i) - b i/d i * (c n i-d i) by field_simp;ring]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add (x i hi) (mul_le_mul (u i) (y i hi) (abs_nonneg _) m)).trans
    (le_trans (show t+M*t ≤ ε*(k/2) by unfold t; field_simp; exact le_of_eq (by ring))
      (by gcongr))

theorem weighted (h : Near a b) (w : ℕ → ℝ) {L V : ℝ}
    (g : Tendsto (fun n => scoreMean n (fun i => |w i|)) atTop (𝓝 L))
    (f : Tendsto (fun n => scoreMean n (fun i => w i*b i)) atTop (𝓝 V)) :
    Tendsto (fun n => scoreMean n (fun i => w i*a n i)) atTop (𝓝 V) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let t := (ε/2)/(|L|+1)
  have p : 0 < t := by unfold t; positivity
  filter_upwards [h _ p,Metric.tendsto_nhds.mp f _ (half_pos e),
    g.eventually (gt_mem_nhds (show L < |L|+1 by linarith [le_abs_self L]))] with n q r s
  apply (dist_triangle _ (scoreMean n (fun i => w i*b i)) _).trans_lt
  have u : dist (scoreMean n (fun i => w i*a n i)) (scoreMean n (fun i => w i*b i)) ≤ ε/2 := by
    rw [Real.dist_eq]
    apply (KM.meanBound _ _ _).trans
    have d : scoreMean n (fun i => |w i|)*t ≤ ε/2 := by
      apply (mul_le_mul_of_nonneg_right s.le p.le).trans
      unfold t
      rw [mul_div_cancel₀ _ (by positivity : |L|+1 ≠ 0)]
    apply le_trans _ d
    unfold KM.deviation scoreMean
    rw [div_mul_eq_mul_div,sum_mul]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i hi
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (q i (mem_range.mp hi)) (abs_nonneg _)
  linarith

end Near

end
end CausalEconometrics.Cox
