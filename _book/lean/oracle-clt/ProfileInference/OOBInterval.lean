import ProfileInference.OOBDrift

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

variable {A : Series μ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem diagonalBound {r d : ℕ → ℝ} (v : ∀ n, 0 ≤ d n)
    (one : ∀ n i, i < n → risk P ((A.one n i).eval U) ≤ r n)
    (two : ∀ n i j, i < n → j < n → i ≠ j →
      risk P ((A.one n i).eval U - (A.two n i j).eval U) ≤ d n)
    {n : ℕ} (hn : 0 < n) : A.budget P U n ≤ r n + n*d n := by
  have row (i) (hi : i ∈ Finset.range n) :
      ∑ j ∈ Finset.range n, A.cost P U n i j ≤ r n + n*d n := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ((if i = j then r n else 0) + d n) := by
        refine Finset.sum_le_sum fun j hj => ?_
        unfold Series.cost
        split
        · exact (one n i (Finset.mem_range.mp hi)).trans (le_add_of_nonneg_right (v n))
        · rename_i ne
          rw [zero_add]
          exact two n i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ne
      _ = _ := by simp [Finset.sum_add_distrib,hi]
  rw [Series.budget,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (n:ℝ)] using
    Finset.sum_le_sum row

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem rateOfUniform {r d : ℕ → ℝ} (v : ∀ n, 0 ≤ d n)
    (one : ∀ n i, i < n → risk P ((A.one n i).eval U) ≤ r n)
    (two : ∀ n i j, i < n → j < n → i ≠ j →
      risk P ((A.one n i).eval U - (A.two n i j).eval U) ≤ d n)
    (riskLimit : Tendsto r atTop (𝓝 0))
    (change : Tendsto (fun (n : ℕ) => n*d n) atTop (𝓝 0)) :
    Tendsto (A.budget P U) atTop (𝓝 0) := by
  have up := riskLimit.add change
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · apply Eventually.of_forall
    intro n
    unfold Series.budget
    apply div_nonneg _ (Nat.cast_nonneg _)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold Series.cost risk
    split <;> exact integral_nonneg fun _ => sq_nonneg _
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact diagonalBound v one two hn

variable [Fintype I] [DecidableEq I] {M : Model μ I}

/-- No independence of the reported forest scores is assumed. -/
theorem stableProjection (s : Sample P μ U) (h : Stable M A P U F) {τ : Z → ℝ}
    (lp : MemLp τ 2 μ) (bridge : ∀ j, ∫ z, M.x j z * (τ z - M.score z) ∂μ = 0) :
    (∀ b, b ≠ M.b → M.loss τ M.b < M.loss τ b) ∧
    ∀ j, let v := Var[M.influence j; μ]
         TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (M.coef U F j n t - M.b j))
           atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) ∧
         TendstoInMeasure P (M.variance U F j) atTop (fun _ => v) ∧
         (0 < v → ∀ z : ℝ, 0 ≤ z →
           WaldLimits P (M.coef U F j) (M.se U F j) (M.b j) (Real.sqrt v) z) :=
  M.bestLinearProjection s (h.approx s) lp bridge

end
end CausalEconometrics.BLP.OOB
