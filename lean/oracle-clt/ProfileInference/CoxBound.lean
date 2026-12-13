import ProfileInference.CoxSegment

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
namespace Design
variable {J Z : Type} [Fintype J] (D : Design Z J) (z : ℕ → Z)
  {r : ℕ → ℝ} {n i : ℕ}

def burden (b : J → ℝ) (a : Z) := exp (lin (D.x a) b) * size (D.x a)

theorem slopeBound (h : Valid r n) (a : i < n) (b c : J → ℝ) {k M : ℝ}
    (p : 0 < k) (q : k ≤ D.denom z r n i b)
    (u : scoreMean n (fun j => D.burden b (z j)) ≤ M) :
    D.slope z r n i b (c-b) ≤ (size (D.x (z i))+M/k)*dist c b := by
  let w := D.weight z r i b
  let v (j) := lin (D.x (z j)) (c-b)
  have ell (j) : |v j| ≤ size (D.x (z j))*dist c b := by
    rw [show v j = _ from delta _ b c]
    exact lip _ _ _
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt a
  have m : 0 ≤ M := by
    apply le_trans _ u
    unfold scoreMean burden size
    positivity
  have num : -moment n w v ≤ (M*n)*dist c b := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mp u) dist_nonneg)
    unfold moment total
    rw [← sum_neg_distrib,sum_mul]
    apply sum_le_sum
    intro j _
    rw [← mul_neg]
    have e : w j ≤ exp (lin (D.x (z j)) b) := by
      apply mul_le_of_le_one_left (exp_pos _).le
      unfold base
      split_ifs <;> linarith [(h i a).1]
    unfold burden
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (ell j)) (D.nonneg z b h a j)).trans
      (mul_le_mul_of_nonneg_right e ((abs_nonneg _).trans (ell j)))
  have bnd : -center n w v ≤ M/k*dist c b := by
    rw [center,← neg_div,div_le_iff₀ (D.pos z b h a)]
    refine num.trans ?_
    have s : k*n ≤ total n w := (le_div_iff₀ hn).mp q
    apply le_trans _ (mul_le_mul_of_nonneg_left s (mul_nonneg (div_nonneg m p.le) dist_nonneg))
    exact le_of_eq (by field_simp)
  unfold slope
  split
  · rw [sub_eq_add_neg,add_mul]
    exact add_le_add ((le_abs_self _).trans (ell i)) bnd
  unfold size
  positivity

theorem localBound (h : Valid r n) (hn : 0 < n) (b c : J → ℝ) {k M L : ℝ}
    (p : 0 < k) (q : ∀ i < n, k ≤ D.denom z r n i b)
    (u : scoreMean n (fun j => D.burden b (z j)) ≤ M)
    (l : scoreMean n (fun j => size (D.x (z j))) ≤ L) :
    D.objective z r n c - D.objective z r n b ≤ (L+M/k)*dist c b := by
  apply (D.upper z h b c).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_le_add_left l (M/k)) dist_nonneg)
  unfold gradient scoreMean
  have e := div_le_div_of_nonneg_right (sum_le_sum (s := range n) (fun i hi =>
    D.slopeBound z h (mem_range.mp hi) b c p (q i (mem_range.mp hi)) u)) (Nat.cast_nonneg (α := ℝ) n)
  rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_div_right_comm,add_div,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)] at e
  exact e

end Design

end
end CausalEconometrics.Cox
