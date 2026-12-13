import ProfileInference.LMTPScore

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

open Gates
abbrev Rows (Ω : Type*) := ℕ → ℕ → Ω → ℝ

theorem productBound (n : ℕ) (f g : ℕ → ℝ) :
    scoreMean n (fun i => |f i * g i|) ≤
      Real.sqrt (scoreMean n (fun i => (f i)^2)) *
      Real.sqrt (scoreMean n (fun i => (g i)^2)) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range n)
    (fun i => |f i|) (fun i => |g i|)
  simp only [sq_abs] at h
  simp only [scoreMean,abs_mul,Real.sqrt_div' _ (Nat.cast_nonneg n),div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F G : Rows Ω}

structure ProductRate (P : Measure Ω) (F G : Rows Ω) : Prop where
  meas : ∀ n i, Measurable (fun t => F n i t * G n i t)
  rate : TendstoInMeasure P (fun (n : ℕ) t => Real.sqrt n *
    (Real.sqrt (square F n t) * Real.sqrt (square G n t))) atTop 0

theorem ProductRate.small (h : ProductRate P F G) :
    Small P (fun n i t => F n i t * G n i t) := by
  apply ofAbsolute h.meas
  apply Gates.squeeze h.rate
  intro n t
  rw [abs_of_nonneg (by unfold scoreMean; positivity)]
  exact mul_le_mul_of_nonneg_left (productBound _ (fun i => F n i t) (fun i => G n i t))
    (Real.sqrt_nonneg _)

def MSE (P : Measure Ω) (F : Rows Ω) :=
  TendstoInMeasure P (square F) atTop 0

theorem msePair (h : MSE P F) (g : MSE P G) (a b : ℝ)
    (m : ∀ n i, Measurable (fun t => a * F n i t + b * G n i t)) :
    MSE P (fun n i t => a * F n i t + b * G n i t) := by
  unfold MSE
  apply pairLimit h g (fun n => by unfold square scoreMean; fun_prop)
  filter_upwards with t
  intro k _ hf hg
  have lim := (hf.const_mul (2*a^2)).add (hg.const_mul (2*b^2))
  rw [mul_zero,mul_zero,add_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => by unfold square scoreMean; positivity)
    (fun j => squareCombo (k j) a b (fun i => F (k j) i t) (fun i => G (k j) i t))

end
end CausalEconometrics.LMTP
