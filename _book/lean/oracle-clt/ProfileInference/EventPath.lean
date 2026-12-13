import OracleCLT

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

/-- Time zero is adoption. Entry zero of an innovation sequence is the initial draw. -/
def response (r : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => x 0
  | k+1 => r * response r x k + x (k+1)

def outcome (r pre : ℝ) (forcing : ℕ → ℝ) : ℕ → ℝ
  | 0 => r * pre + forcing 0
  | k+1 => r * outcome r pre forcing k + forcing (k+1)

theorem difference (r pre : ℝ) (a b : ℕ → ℝ) (k : ℕ) :
    outcome r pre a k - outcome r pre b k = response r (a-b) k := by
  induction k with
  | zero => simp [outcome,response]
  | succ k ih => rw [outcome,outcome,response,← ih,Pi.sub_apply]; ring

theorem sharedInputs (r pre α β : ℝ) (x u δ : ℕ → ℝ) (k : ℕ) :
    outcome r pre (fun t => α + β*x t + u t + δ t) k -
    outcome r pre (fun t => α + β*x t + u t) k = response r δ k := by
  rw [difference]
  congr 2
  ext t
  simp

theorem expansion (r : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    response r x k = ∑ j ∈ range (k+1), r^(k-j) * x j := by
  induction k with
  | zero => simp [response]
  | succ k ih =>
    rw [response,ih,sum_range_succ _ (k+1),mul_sum,Nat.sub_self,pow_zero,one_mul]
    refine congrArg (· + x (k+1)) (sum_congr rfl fun j hj => ?_)
    have h := mem_range.mp hj
    rw [show k+1-j = k-j+1 by omega,pow_succ]; ring

theorem invert (r : ℝ) (x : ℕ → ℝ) (k : ℕ) :
    response r x (k+1) - r * response r x k = x (k+1) := by
  rw [response]; ring

theorem recover (r : ℝ) {x y : ℕ → ℝ} (h : response r x = response r y) :
    x = y := by
  ext k
  cases k with
  | zero => exact congrFun h 0
  | succ k => rw [← invert r x k,← invert r y k,h]

theorem superposition (r β : ℝ) (x z : ℕ → ℝ) (k : ℕ) :
    response r (fun t => x t + β*z t) k =
      response r x k + β * response r z k := by
  simp only [expansion,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

end
end CausalEconometrics.DynamicDID
