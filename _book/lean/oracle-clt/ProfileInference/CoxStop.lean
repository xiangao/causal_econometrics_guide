import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential

def energy (x : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, (x i)^2
def stopped (x : ℕ → ℝ) (B K : ℝ) (i : ℕ) :=
  if B ≤ 1 ∧ energy x i ≤ K then x i else 0

theorem costMono (x : ℕ → ℝ) : Monotone (energy x) := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _)

theorem stoppedCost {x : ℕ → ℝ} {B K : ℝ} {n : ℕ} (p : 0 ≤ K)
    (b : ∀ i < n, |x i| ≤ B) : energy (stopped x B K) n ≤ K+1 := by
  induction n with
  | zero => simp [energy];linarith
  | succ n ih =>
    have e := ih (fun j l => b j (by omega))
    have c : energy (stopped x B K) n ≤ energy x n := by
      apply sum_le_sum
      intro i _
      unfold stopped
      split <;> simp [sq_nonneg]
    rw [energy,sum_range_succ]
    change energy (stopped x B K) n + _ ≤ _
    rw [stopped]
    split
    · rename_i h
      have l := (b n (by omega)).trans h.1
      exact add_le_add (c.trans h.2) (by nlinarith [abs_nonneg (x n),sq_abs (x n)])
    simpa using e

theorem noStop {x : ℕ → ℝ} {B K : ℝ} {n : ℕ} (a : B ≤ 1) (p : energy x n ≤ K) :
    ∀ i < n, stopped x B K i = x i :=
  fun _ l => ite_eq_left ⟨a, (costMono x l.le).trans p⟩

end Sequential

end
end CausalEconometrics.Cox
