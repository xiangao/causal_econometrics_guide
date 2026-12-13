import ProfileInference.KMBound

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Influence

def deviation (n : ℕ) (w v : ℕ → ℝ) := scoreMean n (fun i => |v i-w i|)

theorem meanBound (n : ℕ) (v w : ℕ → ℝ) :
    |scoreMean n v - scoreMean n w| ≤ deviation n w v := by
  unfold deviation scoreMean
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem empBound (n : ℕ) (y v w : ℕ → ℝ) (x : ℝ) (b : Bool) :
    |empirical n y v x b - empirical n y w x b| ≤ deviation n w v := by
  apply (meanBound _ _ _).trans
  unfold deviation scoreMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  dsimp only [count]
  split_ifs <;> simp

theorem transfer (n : ℕ) (y v w : ℕ → ℝ) (F : Curve) (x ε : ℝ)
    (a : deviation n w v ≤ ε) (b : CloseAt F (empirical n y w) ε x) :
    CloseAt F (empirical n y v) (2*ε) x := by
  intro c
  have h := (empBound n y v w x c).trans a
  have g := b c
  rw [abs_le] at h g ⊢
  constructor <;> linarith

def weighted (y : ℕ → ℝ) (event : ℕ → Bool) (w : ℕ → ℝ) : Rows := ⟨y,event,w⟩

theorem markBound {G : ℝ → ℝ} {γ : ℝ} (p : 0 < γ) (support : ∀ t, γ ≤ G t)
    (y : ℕ → ℝ) (event : ℕ → Bool) (v w : ℕ → ℝ) (n : ℕ) :
    deviation n ((weighted y event w).mark G) ((weighted y event v).mark G) ≤
      deviation n w v / γ := by
  unfold deviation scoreMean
  rw [div_right_comm, sum_div _ _ γ]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  have g := support (y i)
  simp only [Rows.mark,Rows.loss,weighted,← sub_div,abs_div,abs_of_pos (p.trans_le g)]
  by_cases h : event i = true
  · simp only [h,↓reduceIte]
    exact div_le_div_of_nonneg_left (abs_nonneg _) p g
  simp [h]; positivity

end
end CausalEconometrics.KM
