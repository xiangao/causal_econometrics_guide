import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

open Influence

def below (x a : ℝ) : ℝ := if x < a then 1 else 0
def through (x a : ℝ) : ℝ := if x ≤ a then 1 else 0

/-- R interpolates between neighboring order statistics. Log preserves
the order and the bracket, though not the interpolation fraction. -/
def rank (n : ℕ) (x : ℕ → ℝ) (u τ : ℝ) :=
  scoreMean n (fun i => below (x i) u) ≤ τ + 1/(n:ℝ) ∧
  τ - 1/(n:ℝ) ≤ scoreMean n (fun i => through (x i) u)

theorem bracket {n k : ℕ} (hn : 0 < n) {x : ℕ → ℝ} {τ u : ℝ}
    (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (least : (k:ℝ) ≤ ((n:ℝ)-1)*τ) (greatest : ((n:ℝ)-1)*τ < k+1)
    (lo : (k:ℝ)+1 ≤ ∑ i ∈ range n, through (x i) u)
    (hi : (∑ i ∈ range n, below (x i) u) ≤ (k:ℝ)+1) :
    rank n x u τ := by
  have p : (0:ℝ) < n := by positivity
  unfold rank scoreMean
  constructor
  · rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
    linarith
  rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']
  linarith

theorem gapBound {a b : ℝ} (h : a < b) (x y : ℝ) :
    through x a ≤ below y b + |x-y|/(b-a) := by
  have e := div_nonneg (abs_nonneg (x-y)) (sub_pos.mpr h).le
  unfold through below
  split_ifs with u v v
  · linarith
  · rw [zero_add,le_div_iff₀ (sub_pos.mpr h)]
    linarith [(abs_le.mp (le_refl |x-y|)).1]
  · linarith
  simpa using e

def error (n : ℕ) (x y : ℕ → ℝ) := scoreMean n (fun i => |x i-y i|)

theorem cdfBound {a b : ℝ} (h : a < b) (x y : ℕ → ℝ) (n : ℕ) :
    scoreMean n (fun i => through (x i) a) ≤
      scoreMean n (fun i => below (y i) b) + error n x y/(b-a) := by
  have e := div_le_div_of_nonneg_right
    (sum_le_sum (s := range n) fun i _ => gapBound h (x i) (y i)) (Nat.cast_nonneg (α := ℝ) n)
  rw [sum_add_distrib,← sum_div,add_div,div_right_comm (∑ i ∈ range n, |x i-y i|)] at e
  exact e

theorem cdfMono {a b : ℝ} (h : a ≤ b) (x : ℕ → ℝ) (n : ℕ) :
    scoreMean n (fun i => below (x i) a) ≤ scoreMean n (fun i => below (x i) b) ∧
    scoreMean n (fun i => through (x i) a) ≤ scoreMean n (fun i => through (x i) b) := by
  unfold scoreMean
  constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
    apply sum_le_sum <;> intro i _ <;> simp only [below, through] <;> split_ifs <;> linarith

end
end CausalEconometrics.IPTW
