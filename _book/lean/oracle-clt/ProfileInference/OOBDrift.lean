import ProfileInference.OOBForest

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

/-- The right factor multiplying the propensity error in the conditional
bias of the binary treatment score. It includes the inverse probabilities. -/
def outcomeFactor (p q y₀ τ m a : ℝ) :=
  ((y₀+p*τ-m)+(q-p)*τ+(2*q-1)*(a-τ))/(q*(1-q))

theorem factorization (p q y₀ τ m a : ℝ) (lo : 0 < q) (hi : q < 1) :
    p*forestScore 1 (y₀+τ) q m a + (1-p)*forestScore 0 y₀ q m a - τ =
      (p-q)*outcomeFactor p q y₀ τ m a := by
  rw [armDrift _ _ _ _ _ _ lo hi,outcomeFactor]
  ring

omit [IsProbabilityMeasure μ] in
theorem driftBound (w : Column Z) {e f : Z → ℝ} (le : MemLp e 2 μ) (lf : MemLp f 2 μ) :
    |∫ z, w.x z * (e z*f z) ∂μ| ≤ Real.sqrt (risk μ e)*Real.sqrt (risk μ f) := by
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (le.norm.integrable_mul lf.norm)
    (Eventually.of_forall fun z => ?_)).trans
  · have cs := integral_mul_norm_le_Lp_mul_Lq (f := e) (g := f)
      Real.HolderConjugate.two_two (by simpa using le) (by simpa using lf)
    simpa only [Pi.mul_apply,Real.rpow_two,Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow,risk] using cs
  simp only [norm_mul,Pi.mul_apply,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (w.unit _)

variable {A : Series μ}

def product (μ : Measure Z) (e f : ℕ → ℕ → Ω → Z → ℝ) (n i : ℕ) (t : Ω) :=
  Real.sqrt (risk μ (e n i t))*Real.sqrt (risk μ (f n i t))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
/-- The identity tests the conditional drift against a projection column
at a fixed training draw. No uniform rate across the subjects is needed. -/
theorem biasOfProduct (w : Column Z) {e f : ℕ → ℕ → Ω → Z → ℝ}
    (le : ∀ n i t, MemLp (e n i t) 2 μ) (lf : ∀ n i t, MemLp (f n i t) 2 μ)
    (law : ∀ n i t, ((A.one n i).weighted w).drift U t =
      ∫ z, w.x z * (e n i t z * f n i t z) ∂μ)
    (int : ∀ n i, Integrable (product μ e f n i) P)
    (small : Tendsto (fun (n : ℕ) => Real.sqrt n * scoreMean n
      (fun i => ∫ t, product μ e f n i t ∂P)) atTop (𝓝 0)) :
    Tendsto ((A.weighted w).bias P U) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small ?_ ?_
  · intro n
    unfold Series.bias scoreMean
    exact mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _)
        (Nat.cast_nonneg _))
  intro n
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i _
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (int n i)
  filter_upwards with t
  change |((A.one n i).weighted w).drift U t| ≤ _
  rw [law]
  exact driftBound w (le n i t) (lf n i t)

end
end CausalEconometrics.BLP.OOB
