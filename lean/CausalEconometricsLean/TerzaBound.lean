import CausalEconometricsLean.TerzaWeights

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

/-- Tangent to the count loss at an arbitrary strictly positive mean. -/
theorem tangent (y m z : ℝ) (hm : 0 < m) :
    m * (1-log m) + (m-y)*z ≤ exp z - y*z := by
  have e := mul_le_mul_of_nonneg_left (add_one_le_exp (z-log m)) hm.le
  rw [exp_sub,exp_log hm,mul_div_cancel₀ _ hm.ne'] at e
  linarith

theorem weightedBound (d : Bool) (x r s u : ℝ) :
    u*offset d x s + u*slope d x s*(r-s) - max 0 (-u)*(r-s)^2/2 ≤
      u*offset d x r := by
  obtain ⟨l,h⟩ := envelope d x r s
  rcases le_total 0 u with e|e
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg e l]
  · rw [max_eq_right (by linarith)]
    nlinarith [mul_le_mul_of_nonpos_left h e]

variable {I : Type} [Fintype I] (d : I → Bool) (x y : I → ℝ)
  (U : Submodule ℝ (I → ℝ))

def loss (a : I → ℝ) (r : ℝ) :=
  ∑ i, (exp (a i + offset (d i) (x i) r) - y i*(a i + offset (d i) (x i) r))

def base (m : I → ℝ) (s : ℝ) :=
  ∑ i, (m i*(1-log (m i)) + (m i-y i)*offset (d i) (x i) s)

def negativeMass (y m : I → ℝ) := ∑ i, max 0 (y i - m i)

def feasible (m : I → ℝ) := (∀ i, 0 < m i) ∧ ∀ a ∈ U, ∑ i, (m i-y i)*a i = 0

/-- No convexity in r and no solution of the inner fit at r is assumed.
The same positive balanced vector m works for every candidate. -/
theorem support {m a : I → ℝ} (bal : feasible y U m) (ha : a ∈ U) (s r : ℝ) :
    base d x y m s + rate d x (m-y) s*(r-s) - negativeMass y m*(r-s)^2/2 ≤ loss d x y a r := by
  have p := bal.2 a ha
  conv_lhs => rw [← add_zero (_ - _),← p]
  unfold base rate negativeMass loss
  simp only [Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Pi.sub_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  have t := tangent (y i) (m i) (a i+offset (d i) (x i) r) (bal.1 i)
  have k := weightedBound (d i) (x i) r s (m i-y i)
  rw [neg_sub] at k
  linarith

theorem cell {m a : I → ℝ} (bal : feasible y U m) (ha : a ∈ U)
    {s r δ : ℝ} (h : |r-s| ≤ δ) :
    base d x y m s - |rate d x (m-y) s| *δ - negativeMass y m*δ^2/2 ≤ loss d x y a r := by
  refine le_trans ?_ (support d x y U bal ha s r)
  have t := mul_le_mul_of_nonneg_left h (abs_nonneg (rate d x (m-y) s))
  rw [← abs_mul] at t
  have e : (r-s)^2 ≤ δ^2 := by nlinarith [sq_abs (r-s),abs_nonneg (r-s)]
  have pos : 0 ≤ negativeMass y m := Finset.sum_nonneg fun _ _ => le_max_left _ _
  linarith [(abs_le.mp t).1,mul_le_mul_of_nonneg_left e pos]

theorem attained {a : I → ℝ} (ha : a ∈ U) (s : ℝ)
    (m : I → ℝ) (fit : ∀ i, m i = exp (a i + offset (d i) (x i) s))
    (bal : feasible y U m) :
    base d x y m s = loss d x y a s := by
  have z := bal.2 a ha
  unfold base loss
  conv_lhs => rw [← add_zero (∑ _, _),← z,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [fit,log_exp]; ring

theorem innerOptimum {a : I → ℝ} (ha : a ∈ U) (s : ℝ)
    (m : I → ℝ) (fit : ∀ i, m i = exp (a i + offset (d i) (x i) s))
    (bal : feasible y U m) (b : I → ℝ) (hb : b ∈ U) :
    loss d x y a s ≤ loss d x y b s := by
  simpa [attained d x y U ha s m fit bal] using support d x y U bal hb s s

end
end CausalEconometrics.Terza
