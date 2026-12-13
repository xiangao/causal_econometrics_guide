import ProfileInference.SolverGap

namespace CausalEconometrics.Regression.Descent
noncomputable section
open scoped Classical

/-- A fixed step small enough for the curvature bound and no larger
than one, so that a convex combination stays feasible. -/
def step (ε C : ℝ) := ε / (ε + 2*C)

def dropSize (ε C : ℝ) := step ε C * ε / 2

variable {ε C : ℝ}

theorem stepPos (pos : 0 < ε) (nn : 0 ≤ C) : 0 < step ε C :=
  div_pos pos (by positivity)

theorem stepLe (pos : 0 < ε) (nn : 0 ≤ C) : step ε C ≤ 1 :=
  (div_le_one (by positivity)).mpr (by linarith)

theorem dropPos (pos : 0 < ε) (nn : 0 ≤ C) : 0 < dropSize ε C :=
  div_pos (mul_pos (stepPos pos nn) pos) two_pos

theorem decrease (pos : 0 < ε) (nn : 0 ≤ C) {x y : ℝ}
    (move : y ≤ x - step ε C * ε + (step ε C)^2 * C) :
    y ≤ x - dropSize ε C := by
  have eq : step ε C * (ε + 2*C) = ε := div_mul_cancel₀ _ (by positivity)
  have hp := stepPos pos nn
  have le : step ε C * C ≤ ε / 2 := by nlinarith
  unfold dropSize
  nlinarith [mul_le_mul_of_nonneg_left le hp.le]

variable {S : Type*}

/-- Stop at the first successful test. The input budget bounds the
number of updates even for samples without an exact logistic fit. -/
def run (pass : S → Prop) (next : S → S) : ℕ → S → S
  | 0, x => x
  | n+1, x => if pass x then x else run pass next n (next x)

def budget (initial δ : ℝ) := ⌊initial / δ⌋₊ + 1

theorem finite {pass inv : S → Prop} {next : S → S} {δ : ℝ} (pos : 0 < δ)
    (cost : S → ℝ) (lower : ∀ x, inv x → 0 ≤ cost x)
    (move : ∀ x, inv x → ¬pass x → inv (next x) ∧ cost (next x) ≤ cost x - δ)
    {x : S} (start : inv x) :
    let y := run pass next (budget (cost x) δ) x
    inv y ∧ pass y := by
  have aux (n : ℕ) (b : S) (hb : inv b) (maxCost : cost b < n * δ) :
      inv (run pass next n b) ∧ pass (run pass next n b) := by
    induction n generalizing b with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at maxCost
      exact False.elim ((lower b hb).not_gt maxCost)
    | succ n ih =>
      rw [run]
      split
      · exact ⟨hb,‹_›⟩
      · obtain ⟨good,le⟩ := move b hb ‹_›
        rw [Nat.cast_succ] at maxCost
        exact ih _ good (by linarith)
  apply aux _ x start
  rw [budget,Nat.cast_succ,← div_lt_iff₀ pos]
  exact Nat.lt_floor_add_one _

end
end CausalEconometrics.Regression.Descent
