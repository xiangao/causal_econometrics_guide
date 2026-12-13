import ProfileInference.Sensitivity

open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.ProfileInference.Quantile
open Influence
noncomputable section

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]

/-- The dual variable already includes the arm indicator and inverse odds.
The objective and column residuals use the full sample divisor. -/
structure DualCheck (n : ℕ) (x : ℕ → I) (a y : ℕ → ℝ) (p : I → ℝ)
    (τ : ℝ) (w : I → K → ℝ) (b : K → ℝ) (d : ℕ → ℝ) (tol : ℝ) : Prop where
  box : ∀ i < n, let v := odds (p (x i)) * a i
    0 ≤ v ∧ -τ*v ≤ d i ∧ d i ≤ (1-τ)*v
  columns : ∀ j, |scoreMean n (fun i => d i * w (x i) j)| ≤ tol
  gap : risk n x a y p τ (predictor w b) + scoreMean n (fun i => d i * y i) ≤ tol

/-- Exact dual feasibility certifies optimality. Small column residuals
cost at most their tolerance times the benchmark coefficient one-norm. -/
theorem DualCheck.compare {n : ℕ} {x : ℕ → I} {a y : ℕ → ℝ} {p : I → ℝ}
    {τ : ℝ} {w : I → K → ℝ} {b : K → ℝ} {d : ℕ → ℝ} {tol : ℝ}
    (ok : DualCheck n x a y p τ w b d tol) (c : K → ℝ) :
    risk n x a y p τ (predictor w b) ≤ risk n x a y p τ (predictor w c) +
      (1 + ∑ j, |c j|) * tol := by
  let E := fun j => scoreMean n (fun i => d i * w (x i) j)
  have low : scoreMean n (fun i => d i * (predictor w c (x i) - y i)) ≤
      risk n x a y p τ (predictor w c) := by
    rw [riskRows]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨_,lo,up⟩ := ok.box i (Finset.mem_range.mp hi)
    unfold loss
    rcases le_total (predictor w c (x i)) (y i) with h|h
    · rw [max_eq_left (sub_nonpos.mpr h)]
      linarith [mul_le_mul_of_nonpos_right lo (sub_nonpos.mpr h)]
    · rw [max_eq_right (sub_nonneg.mpr h)]
      linarith [mul_le_mul_of_nonneg_right up (sub_nonneg.mpr h)]
  have eq : scoreMean n (fun i => d i * (predictor w c (x i) - y i)) =
      ∑ j, c j * E j - scoreMean n (fun i => d i * y i) := by
    simp only [scoreMean,predictor,E,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,
      ← mul_div_assoc,← Finset.sum_div,sub_div]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  have cost : -(∑ j, c j * E j) ≤ (∑ j, |c j|) * tol := by
    rw [← Finset.sum_neg_distrib,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ok.columns j) (abs_nonneg _)
  rw [eq] at low
  linarith [ok.gap]

variable {Ω S J : Type*} [MeasurableSpace Ω] [Fintype J]

theorem Fit.ofDual {P : Measure Ω} [IsProbabilityMeasure P] {obs : ℕ → Ω → S}
    {x : S → I} {a y : S → ℝ} {L : ℝ} {z : I → J → ℝ} {w : I → K → ℝ}
    {β : ℕ → Ω → J → ℝ} {γ : ℕ → Ω → K → ℝ}
    (meas : ∀ n, AEMeasurable (estimate obs x a y z w L β γ n) P)
    (tol : ℕ → Ω → ℝ) (mt : ∀ n, AEMeasurable (tol n) P)
    (small : TendstoInMeasure P tol atTop 0)
    (passes : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ d,
      DualCheck n (fun i => x (obs i ω)) (fun i => a (obs i ω)) (fun i => y (obs i ω))
        (prob z (β n ω)) (level L) w (γ n ω) d (tol n ω))
    (c : K → ℝ) : Fit P obs x a y z w L c β γ := by
  let B := 1 + ∑ j, |c j|
  refine ⟨meas,fun n ω => B * tol n ω,?_,?_⟩
  · apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => (aemeasurable_const.mul (mt n)).aestronglyMeasurable)).2
    intro ns inc
    obtain ⟨r,hr,lim⟩ := (small.comp inc.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨r,hr,?_⟩
    filter_upwards [lim] with ω h
    simpa using (h.const_mul B)
  · filter_upwards [passes] with ω pass
    filter_upwards [pass] with n hn
    obtain ⟨d,ok⟩ := hn
    exact ok.compare c

end
end CausalEconometrics.ProfileInference.Quantile
