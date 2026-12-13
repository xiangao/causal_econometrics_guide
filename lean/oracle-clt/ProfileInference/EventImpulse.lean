import ProfileInference.EventPath

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

theorem update (r : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    response r x (k+1) = r * response r x k + x (k+1) := rfl

theorem secondOrder (r d : ℝ) (e : ℕ → ℝ) (k : ℕ) :
    response r (response d e) (k+2) =
    (r+d) * response r (response d e) (k+1) - r*d * response r (response d e) k +
      e (k+2) := by
  rw [update r _ (k+1),update d _ (k+1),update r _ k]
  ring

theorem otherRecursion (r d : ℝ) (e : ℕ → ℝ) (k : ℕ) :
    response r (response d e) (k+1) =
      d * response r (response d e) k + response r e (k+1) := by
  induction k with
  | zero => simp [response]; ring
  | succ k ih =>
    rw [secondOrder, ih, update r e (k+1)]
    ring

/-- Exchanging persistence parameters preserves every total, even for nonzero innovations. -/
theorem exchange (r d : ℝ) (e : ℕ → ℝ) :
    response r (response d e) = response d (response r e) := by
  ext k
  induction k with
  | zero => rfl
  | succ k ih => rw [otherRecursion,ih,update d _ k]

def impulse (a : ℝ) : ℕ → ℝ
  | 0 => a
  | _+1 => 0

theorem singleImpulse (d a : ℝ) (k : ℕ) :
    response d (impulse a) k = d^k * a := by
  induction k with
  | zero => simp [response,impulse]
  | succ k ih => rw [response,impulse,ih,pow_succ]; ring

theorem impulseKernel (r d a : ℝ) (k : ℕ) :
    (r-d) * response r (response d (impulse a)) k = (r^(k+1)-d^(k+1))*a := by
  induction k with
  | zero => simp [response,impulse]
  | succ k ih =>
    rw [update r _ k,singleImpulse,pow_succ r (k+1),pow_succ d (k+1)]
    linear_combination r * ih

theorem repeatedRoot (r a : ℝ) (k : ℕ) :
    response r (response r (impulse a)) k = (k+1 : ℝ)*r^k*a := by
  induction k with
  | zero => simp [response,impulse]
  | succ k ih =>
    rw [update r _ k,ih,singleImpulse,pow_succ,Nat.cast_succ]
    ring

theorem differentIncrements {r d a : ℝ} (h : r ≠ d) (ha : a ≠ 0) :
    response r (impulse a) 1 ≠ response d (impulse a) 1 := by
  rw [singleImpulse,singleImpulse,pow_one,pow_one]
  exact fun he => h (mul_right_cancel₀ ha he)

end
end CausalEconometrics.DynamicDID
