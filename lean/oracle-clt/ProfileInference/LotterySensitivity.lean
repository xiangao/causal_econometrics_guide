import ProfileInference.LotteryBinary

open Finset
namespace CausalEconometrics.Lottery
noncomputable section

/-- Unnormalized relative probability per assignment in each count class.
The multiplier for replacing a failure on the right by a success is
at least 1/G. Empty classes can be filled in by interpolation. -/
def Bounded (n : ℕ) (G : ℝ) (q : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ ∀ j < n, q j ≤ G * q (j+1)

def tilt (n : ℕ) (G : ℝ) (j : ℕ) := G^(n-j)

variable {n : ℕ} {q : ℕ → ℝ} {G : ℝ}

theorem tight (g : 0 < G) : Bounded n G (tilt n G) := by
  refine ⟨fun _ => pow_nonneg g.le _,fun i hi => ?_⟩
  unfold tilt
  rw [show n-i = n-(i+1)+1 by omega,pow_succ']

theorem relative (h : Bounded n G q) (g : 0 < G) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    q i * tilt n G j ≤ tilt n G i * q j := by
  induction j,ij using Nat.le_induction with
  | base => exact (mul_comm _ _).le
  | succ j ij ih =>
    have z := ih (by omega)
    rw [mul_comm (tilt n G i)] at z
    have e : tilt n G j = G * tilt n G (j+1) := by
      unfold tilt
      rw [show n-j = n-(j+1)+1 by omega,pow_succ']
    rw [e] at z
    apply le_of_mul_le_mul_left _ g
    calc
      _ = q i * (G * tilt n G (j+1)) := by ring
      _ ≤ q j * tilt n G i := z
      _ ≤ G * q (j+1) * tilt n G i := mul_le_mul_of_nonneg_right (h.2 j jn)
        (pow_nonneg g.le _)
      _ = _ := by ring

def low (D : Finset ℕ) (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ j ∈ D with j ≤ k, w j) / (∑ j ∈ D, w j)

theorem compare (D : Finset ℕ) (k : ℕ) (f g : ℕ → ℝ)
    (fp : 0 < ∑ i ∈ D, f i) (gp : 0 < ∑ i ∈ D, g i)
    (h : ∀ i ∈ D, ∀ j ∈ D, i ≤ k → k < j → f i * g j ≤ g i * f j) :
    low D k f ≤ low D k g := by
  rw [low,low,div_le_div_iff₀ fp gp]
  conv_lhs => rhs; rw [← sum_filter_add_sum_filter_not D (fun i => i ≤ k)]
  conv_rhs => rhs; rw [← sum_filter_add_sum_filter_not D (fun i => i ≤ k)]
  rw [mul_add,mul_add,mul_comm (∑ i ∈ D with i ≤ k, f i) (∑ i ∈ D with i ≤ k, g i),
    add_le_add_iff_left,sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun j hj => h i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    (mem_filter.mp hi).2 (lt_of_not_ge (mem_filter.mp hj).2)

def weighted (N K n : ℕ) (q : ℕ → ℝ) (j : ℕ) : ℝ := ways N K n j * q j

theorem worst (N K k : ℕ) (h : Bounded n G q) (g : 0 < G)
    (fp : 0 < ∑ i ∈ range (n+1), weighted N K n q i)
    (gp : 0 < ∑ i ∈ range (n+1), weighted N K n (tilt n G) i) :
    low (range (n+1)) k (weighted N K n q) ≤
    low (range (n+1)) k (weighted N K n (tilt n G)) := by
  refine compare _ _ _ _ fp gp fun i _ j hj ik kj => ?_
  have e := relative h g (ik.trans kj.le) (Nat.le_of_lt_succ (mem_range.mp hj))
  unfold weighted
  rw [mul_mul_mul_comm,mul_mul_mul_comm (ways N K n i : ℝ) (tilt n G i)]
  exact mul_le_mul_of_nonneg_left e (by positivity)

end
end CausalEconometrics.Lottery
