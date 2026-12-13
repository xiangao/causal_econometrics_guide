import ProfileInference.KMPercentile

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open ATT Influence IPTW

theorem capError {n : ℕ} (hn : 0 < n) (x y z : ℕ → ℝ) {u q M : ℝ}
    (hu : u ≤ q+1) (b : ∀ i, |z i| ≤ M) :
    deviation n (fun i => z i * clip q (x i)) (fun i => z i * clip u (y i)) ≤
      M * exp (q+1) * (|q-u| + error n x y) := by
  have row (i) : |z i * clip u (y i) - z i * clip q (x i)| ≤
      M * exp (q+1) * (|q-u| + |x i-y i|) := by
    rw [abs_sub_comm,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul (b i) (clipBound (by linarith) hu _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (b i))
  unfold deviation error scoreMean
  apply (div_le_div_of_nonneg_right (sum_le_sum (s := range n) (fun i _ => row i))
    (Nat.cast_nonneg (α := ℝ) n)).trans
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_div_assoc,add_div,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω} {U : ℕ → Ω → Z}
  {x z : Z → ℝ} {q level M : ℝ}

/-- z is the arm indicator divided by the population mean of the
capped arm weight. The common scale cancels from each risk ratio. -/
theorem capped (data : Sample μ P U) (m : Measurable x) (p : ∀ a, 0 ≤ x a)
    (b : ∀ a, z a ∈ Set.Icc 0 M)
    (lo : ∀ t < q, law P x (fun _ => 1) t false < level)
    (hi : ∀ t, q < t → level < law P x (fun _ => 1) t true)
    {y : ℕ → ℕ → Ω → ℝ} {u : ℕ → Ω → ℝ}
    (r : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, rank n (fun i => y n i ω) (u n ω) level)
    (fit : ∀ᵐ ω ∂μ, Tendsto (fun n =>
      error n (fun i => x (U i ω)) (fun i => y n i ω)) atTop (𝓝 0)) :
    Learns μ U (fun a => z a * clip q (x a))
      (fun n i ω => z (U i ω) * clip (u n ω) (y n i ω)) := by
  constructor
  · exact Eventually.of_forall fun ω n i _ => mul_nonneg (b _).1 (exp_pos _).le
  filter_upwards [percentile data m p lo hi r fit,fit] with ω lim h
  have c : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  have e := (((c.sub lim).abs).add h).const_mul (M * exp (q+1))
  simp only [sub_self,abs_zero,add_zero,mul_zero] at e
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
  · filter_upwards with n
    unfold deviation scoreMean
    positivity
  filter_upwards [lim.eventually_le_const (show q < q+1 by linarith),
    eventually_gt_atTop (0:ℕ)] with n l hn
  exact capError hn _ _ _ l (fun i => by rw [abs_of_nonneg (b _).1]; exact (b _).2)

end
end CausalEconometrics.KM
