import ProfileInference.BLPLimit

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

def size (B : Matrix I I ℝ) := ∑ j, ∑ k, |B j k|
def total (b : I → ℝ) := ∑ k, |b k|

omit [DecidableEq I] in
theorem sizeLim {B : ℕ → Matrix I I ℝ} {A : Matrix I I ℝ}
    (h : ∀ j k, Tendsto (fun n => B n j k) atTop (𝓝 (A j k))) :
    Tendsto (fun n => size (B n)) atTop (𝓝 (size A)) :=
  tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => (h j k).abs

omit [DecidableEq I] in
theorem totalLim {b : ℕ → I → ℝ}
    (h : ∀ j, Tendsto (fun n => b n j) atTop (𝓝 0)) :
    Tendsto (fun n => total (b n)) atTop (𝓝 0) := by
  simpa only [total,abs_zero,Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun j _ => (h j).abs)

theorem hcBound (w v h r d u A C E L T : ℝ)
    (hw : |w| ≤ A) (hv : |v| ≤ C) (gap : |w-v| ≤ E)
    (hh : |h| ≤ L) (ht : |u| ≤ T) (le : L ≤ 1/2) :
    (w*(r+d-u)/(1-h) - v*r)^2 ≤
      8*(E+L*C)^2*r^2 + 16*A^2*(d^2+T^2) := by
  have p : 1/2 ≤ 1-h := by linarith [le_abs_self h]
  have nz : 0 < 1-h := by linarith
  have a : |w-v+h*v| ≤ E+L*C :=
    (abs_add_le _ _).trans (add_le_add gap (by
      rw [abs_mul]
      exact mul_le_mul hh hv (abs_nonneg _) ((abs_nonneg _).trans hh)))
  have sq {x y : ℝ} (b : |x| ≤ y) : x^2 ≤ y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) b 2
  have b : (d-u)^2 ≤ 2*(d^2+T^2) := by nlinarith only [sq_nonneg (d+u),sq ht]
  have main (x y : ℝ) : ((x+y)/(1-h))^2 ≤ 8*(x^2+y^2) := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p 2)
      (show 0 ≤ 8*(x^2+y^2) by positivity)
    nlinarith only [t,sq_nonneg (x-y)]
  rw [show w*(r+d-u)/(1-h) - v*r = ((w-v+h*v)*r+w*(d-u))/(1-h) by
    field_simp; ring]
  apply (main _ _).trans
  rw [mul_pow,mul_pow, mul_add]
  have e₁ := mul_le_mul_of_nonneg_right (sq a) (sq_nonneg r)
  have e₂ := mul_le_mul (sq hw) b (sq_nonneg _) (sq_nonneg _)
  linarith only [e₁,e₂]

namespace Model
variable (M : Model μ I)

def hat (B : Matrix I I ℝ) (n : ℕ) (z : Z) :=
  (∑ j, M.x j z * M.weight B j z) / n

omit [IsProbabilityMeasure μ] in
theorem rowWeight (B : Matrix I I ℝ) (j : I) (z : Z) :
    |M.weight B j z| ≤ ∑ k, |B j k| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (M.unit k z)

omit [IsProbabilityMeasure μ] in
theorem weightBound (B : Matrix I I ℝ) (j : I) (z : Z) :
    |M.weight B j z| ≤ size B :=
  (M.rowWeight B j z).trans (Finset.single_le_sum (f := fun i => ∑ k, |B i k|)
    (fun i _ => by positivity) (Finset.mem_univ j))

omit [IsProbabilityMeasure μ] in
theorem hatBound (B : Matrix I I ℝ) (n : ℕ) (z : Z) :
    |M.hat B n z| ≤ size B / n := by
  rw [hat,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (M.unit j z)).trans (M.rowWeight B j z)

omit [IsProbabilityMeasure μ] in
theorem predBound (b : I → ℝ) (z : Z) :
    |predict M.x b z - predict M.x M.b z| ≤ total (b-M.b) := by
  rw [predict,predict,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (M.unit j z)

end Model

end
end CausalEconometrics.BLP
