import ProfileInference.EntropyIntervals

open Filter MeasureTheory
open scoped Topology
namespace CausalEconometrics.Entropy
open Regression Bootstrap
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {x : I → J → ℝ} {z : I → K → ℝ} {a q : I → ℝ} {b : J → ℝ} {d : K → ℝ}

/-- WeightIt 2.0.0, exact balance with unit sampling and base weights.
The package fits exp(-Z d) and divides by the treated count. -/
def gradient (z : I → K → ℝ) (a q : I → ℝ) (d : K → ℝ) (k : K) :=
  (∑ i, z i k * (q i * (a i - (1-a i) * odds z (-d) i))) / share a q

theorem gradientTransform (M : J → K → ℝ)
    (design : ∀ i j, x i j = ∑ k, M j k * z i k)
    (same : ∀ i, (1-a i)*odds x b i = (1-a i)*odds z (-d) i)
    (mass : 0 < share a q) (j : J) :
    moments x a (q,b) j = -share a q * ∑ k, M j k * gradient z a q d k := by
  unfold moments columns gradient
  simp only [design,same,Finset.sum_mul,← mul_div_assoc,← Finset.sum_div,Finset.mul_sum]
  rw [eq_div_iff mass.ne',Finset.sum_comm]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem gradientBound (M : J → K → ℝ)
    (design : ∀ i j, x i j = ∑ k, M j k * z i k)
    (same : ∀ i, (1-a i)*odds x b i = (1-a i)*odds z (-d) i)
    (mass : 0 < share a q) {ε : ℝ} (pos : 0 ≤ ε)
    (pass : ∀ j, share a q * ((∑ k, |M j k|) * ‖gradient z a q d‖) ≤ ε) :
    ‖moments x a (q,b)‖ ≤ ε := by
  apply (pi_norm_le_iff_of_nonneg pos).mpr
  intro j
  rw [gradientTransform M design same mass,norm_mul,norm_neg,Real.norm_of_nonneg mass.le]
  apply le_trans _ (pass j)
  apply mul_le_mul_of_nonneg_left _ mass.le
  rw [Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul,Real.norm_eq_abs (M j k)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ k) (abs_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] [LinearOrder I] [LocallyFiniteOrderBot I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    {p : I → ℝ} {r : Solver I J} {s : Solver I K}

/-- The coordinate change can vary by sample. Test it on the actual
gradient instead of interpreting a fixed warning threshold as a rate. -/
theorem precisionFromGradient (sample : UniformSeeds P U) (hp : Weights p)
    (h : Model x a p)
    (check : ∀ q : ℕ → I → ℝ, Tendsto q atTop (𝓝 p) → ∀ᶠ n in atTop,
      ∃ Z : I → K → ℝ, ∃ M : J → K → ℝ,
      (∀ i j, x i j = ∑ k, M j k * Z i k) ∧
      (∀ i, (1-a i)*odds x (r n (q n)) i = (1-a i)*odds Z (-(s n (q n))) i) ∧
      ∀ j, share a (q n) * ((∑ k, |M j k|) * ‖gradient Z a (q n) (s n (q n))‖) ≤ (root n)⁻¹) :
    Precision P U x a p r := by
  apply precisionFromCheck sample hp
  intro q lim
  filter_upwards [check q lim,lim.eventually h.near] with n hn hq
  obtain ⟨Z,M,design,same,pass⟩ := hn
  exact gradientBound M design same hq.mass (inv_nonneg.mpr (Real.sqrt_nonneg _)) pass

end
end CausalEconometrics.Entropy
