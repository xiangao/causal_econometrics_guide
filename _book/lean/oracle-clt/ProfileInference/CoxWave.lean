import ProfileInference.LocalRegular

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

namespace Sequential
open Complex

def jump (x : ℝ) : ℂ := 1 + ↑x * I
def damp (x : ℝ) : ℂ := jump x * ↑(Real.exp (-(x^2)/2))

theorem jumpNorm (x : ℝ) : ‖jump x‖ ≤ Real.exp (x^2/2) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [Complex.sq_norm,Complex.normSq_apply, sq (Real.exp _),← Real.exp_add,
    show x^2/2+x^2/2 = x^2 by ring]
  simp only [jump,add_re,add_im,one_re,one_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im]
  linarith [Real.add_one_le_exp (x^2)]

theorem contract (x : ℝ) : ‖damp x‖ ≤ 1 := by
  rw [damp,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_right (jumpNorm x) (Real.exp_pos _).le).trans
  rw [← Real.exp_add,show x^2/2 + -(x^2)/2 = 0 by ring,Real.exp_zero]

theorem cubic {x : ℝ} (p : |x| ≤ 1) :
    ‖Efficiency.wave 1 x - (jump x - Complex.ofReal (x^2/2))‖ ≤ |x|^3 := by
  have b := Complex.exp_bound (x := ↑x * I) (by simpa using p) (n := 3) (by decide)
  have eq : (∑ m ∈ range 3, ((x:ℂ)*I)^m / ↑m.factorial) = jump x - Complex.ofReal (x^2/2) := by
    norm_num [sum_range_succ,Nat.factorial,jump,mul_pow,I_sq]
    ring
  rw [eq] at b
  rw [Efficiency.wave,one_mul]
  apply b.trans
  norm_num [Nat.factorial]
  nlinarith [show 0 ≤ |x|^3 by positivity]

theorem error {x : ℝ} (p : |x| ≤ 1) : ‖Efficiency.wave 1 x - damp x‖ ≤ 4*|x|^3 := by
  let a := -(x^2)/2
  have pa : |a| ≤ 1 := by unfold a; rw [abs_le]; constructor <;> nlinarith [sq_abs x,abs_nonneg x]
  have l : ‖jump x‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    simp; linarith
  have m : ‖(↑(Real.exp a - 1 - a) : ℂ)‖ ≤ a^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_exp_sub_one_sub_id_le pa
  have eq : jump x - Complex.ofReal (x^2/2) - damp x =
      -(jump x * ↑(Real.exp a - 1 - a)) - ↑x * I * ↑a := by
    unfold damp jump a
    push_cast
    ring
  apply (norm_sub_le_norm_sub_add_norm_sub _ (jump x - Complex.ofReal (x^2/2)) _).trans
  rw [eq]
  refine (add_le_add (cubic p) (norm_sub_le _ _)).trans ?_
  rw [norm_neg,norm_mul,norm_mul ((x:ℂ) * I),norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real x,Complex.norm_real a,Real.norm_eq_abs,Real.norm_eq_abs]
  apply (add_le_add_right (add_le_add_left (mul_le_mul l m (norm_nonneg _) (by norm_num)) _) _).trans
  have ha : |a| = |x|^2/2 := by simp [a,abs_div,sq_abs]
  rw [← sq_abs a,ha]
  nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ |x|^3 by positivity),
    show 0 ≤ |x|^3 by positivity]

end Sequential

end
end CausalEconometrics.Cox
