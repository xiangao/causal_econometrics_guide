import CausalEconometricsLean.TerzaLaw

open MeasureTheory ProbabilityTheory Filter Set Real
namespace CausalEconometrics.Terza
noncomputable section

open PoissonIV

theorem increasing : StrictMono Φ := by
  apply strictMono_of_deriv_pos
  intro x
  exact (standardNormalCDFDerivative x).deriv.symm ▸ (standardNormalScore x).2.1

/-- Divide out the conditional mean of the log-normal disturbance.
The resulting treated contribution is the shifted probit probability. -/
theorem tilted (d : Bool) (x r : ℝ) :
    prob d x * (h d x r / exp (r^2/2)) = prob d (x+r) := by
  rw [h]
  have p := positive d x
  field_simp
  ring

/-- Earlier treatment affects the earlier multiplier. At the later date
the normalized error averages to one independently of earlier treatment. -/
def gap (x r a c : ℝ) :=
  prob false x * exp c * (1 - h false x r / exp (r^2/2)) +
  prob true x * exp (c+a) * (1 - h true x r / exp (r^2/2))

theorem bias (x r a c : ℝ) :
    gap x r a c = exp c * (exp a - 1) * (Φ x - Φ (x+r)) := by
  have e := tilted false x r
  have f := tilted true x r
  rw [lower,lower] at e
  rw [gap,lower,exp_add]
  change (1-Φ x) * exp c * (1 - h false x r / exp (r^2/2)) +
    Φ x * (exp c * exp a) * (1 - h true x r / exp (r^2/2)) = _
  change Φ x * (h true x r / exp (r^2/2)) = Φ (x+r) at f
  linear_combination -exp c * e - exp c * exp a * f

theorem negativeGap (x r a c : ℝ) (hr : 0 < r) (ha : 0 < a) :
    gap x r a c < 0 := by
  rw [bias]
  exact mul_neg_of_pos_of_neg (mul_pos (exp_pos _) (sub_pos.mpr (one_lt_exp_iff.mpr ha)))
    (sub_neg.mpr (increasing (lt_add_of_pos_right x hr)))

/-- Expected ratio at a candidate treatment slope b after dividing by
the unit scale. The other slope is held at its structural value. -/
def candidate (x r a b : ℝ) :=
  prob false x * (h false x r / exp (r^2/2)) +
  exp (a-b) * (prob true x * (h true x r / exp (r^2/2)))

theorem atSlope (x r a b : ℝ) :
    candidate x r a b = 1 + (exp (a-b)-1)*Φ (x+r) := by
  rw [candidate,tilted,tilted,lower]
  change 1-Φ (x+r) + exp (a-b)*Φ (x+r) = _
  ring

theorem pairRank {x y : ℝ} (hxy : x < y) (r a b : ℝ) :
    candidate x r a b = candidate y r a b ↔ a = b := by
  rw [atSlope,atSlope,add_right_inj,← sub_eq_zero,← mul_sub,mul_eq_zero,
    or_iff_left (sub_ne_zero.mpr (increasing (add_lt_add_right hxy r)).ne),sub_eq_zero,
    exp_eq_one_iff,sub_eq_zero]

end
end CausalEconometrics.Terza
