import ProfileInference.EventImpulse

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

def permanent (r a : ℝ) := response r (fun _ => a)

theorem growth (r a : ℝ) (k : ℕ) :
    permanent r a (k+1) = permanent r a k + r^(k+1)*a := by
  unfold permanent
  induction k with
  | zero => simp [response]; ring
  | succ k ih =>
    rw [update r _ (k+1),ih,pow_succ r (k+1)]
    rw [update r _ k] at ih
    linear_combination ih

theorem geometric (r a : ℝ) (k : ℕ) :
    permanent r a k = (∑ j ∈ range (k+1), r^j)*a := by
  induction k with
  | zero => simp [permanent,response]
  | succ k ih => rw [growth,ih,sum_range_succ _ (k+1),add_mul]

theorem gap (r a : ℝ) (k : ℕ) :
    permanent r a k - a = (∑ j ∈ range k, r^(j+1))*a := by
  induction k with
  | zero => simp [permanent,response]
  | succ k ih => rw [growth,sum_range_succ,add_mul]; linarith

theorem strictGap {r a : ℝ} (hr : 0 < r) (ha : a ≠ 0) :
    StrictMono (fun k => |permanent r a k - a|) := by
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [gap,abs_mul]
  have h : ∀ n : ℕ, 0 ≤ ∑ j ∈ range n, r^(j+1) :=
    fun n => sum_nonneg fun j _ => by positivity
  rw [abs_of_nonneg (h k),abs_of_nonneg (h (k+1)),sum_range_succ _ k]
  exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity)) (abs_pos.mpr ha)

theorem longRun {r : ℝ} (hr : |r| < 1) (a : ℝ) :
    Tendsto (permanent r a) atTop (𝓝 (a/(1-r))) := by
  have h := (hasSum_geometric_of_abs_lt_one hr).tendsto_sum_nat
  have l := (h.comp (tendsto_add_atTop_nat 1)).mul_const a
  simpa only [funext (geometric r a),Function.comp_def,div_eq_mul_inv,mul_comm] using l

def window (J : ℕ) (x : ℕ → ℝ) (k : ℕ) := if k ≤ J then x k else 0

theorem withinWindow (r : ℝ) (J : ℕ) (x : ℕ → ℝ) {k : ℕ} (hk : k ≤ J) :
    response r (window J x) k = response r x k := by
  rw [expansion,expansion]
  refine sum_congr rfl fun j hj => ?_
  rw [window,ite_eq_left (le_trans (Nat.le_of_lt_succ (mem_range.mp hj)) hk)]

theorem afterWindow (r : ℝ) (J : ℕ) (x : ℕ → ℝ) (m : ℕ) :
    response r (window J x) (J+m) = r^m * response r x J := by
  induction m with
  | zero => simp [withinWindow]
  | succ m ih =>
    rw [← Nat.add_assoc,update,ih,window,ite_eq_right (by omega),pow_succ]
    ring

end
end CausalEconometrics.DynamicDID
