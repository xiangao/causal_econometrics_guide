import ProfileInference.Delta

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

/-- Second order expansion on the imaginary axis, including large arguments. -/
theorem remainder (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - (1 + x * Complex.I - (x:ℂ)^2 / 2)‖ ≤
      4 * |x|^3 := by
  by_cases h : |x| ≤ 1
  · have h' : ‖(x:ℂ) * Complex.I‖ ≤ 1 := by simpa using h
    have b := Complex.exp_bound h' (n := 3) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq] at b
    convert b.trans (show |x| ^ 3 * (2 / 9 : ℝ) ≤ 4 * |x| ^ 3 by
      nlinarith [pow_nonneg (abs_nonneg x) 3]) using 2
    ring_nf
  · have b := (norm_sub_le (Complex.exp (x * Complex.I))
        (1 + x * Complex.I - (x:ℂ)^2 / 2)).trans
      (add_le_add le_rfl ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)))
    norm_num [Complex.norm_exp_ofReal_mul_I,norm_div] at b
    apply b.trans
    have h1 : 1 ≤ |x| := le_of_not_ge h
    have h2 := pow_le_pow_right₀ h1 (show 2 ≤ 3 by decide)
    nlinarith [sq_abs x,sq_nonneg (|x|-1)]

def avg (x : ℕ → ℝ) (n : ℕ) := (∑ i ∈ Finset.range n, x i) / (n:ℝ)

def dev (x : ℕ → ℝ) (n i : ℕ) := x i - avg x n

def moment2 (x : ℕ → ℝ) (n : ℕ) := avg (fun i => (dev x n i)^2) n

theorem sampleVariance (x : ℕ → ℝ) (n : ℕ) :
    moment2 x n = avg (fun i => (x i)^2) n - (avg x n)^2 := by
  by_cases h : n = 0
  · simp [h, moment2,avg]
  unfold moment2 dev
  simp only [sub_sq,avg,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp
  ring

theorem cubeBound (x y : ℝ) : |x-y|^3 ≤ 4 * (|x|^3 + |y|^3) := by
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 3).trans
  nlinarith [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))
    (sq_nonneg (|x|-|y|))]

def phi (x : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (∑ i ∈ Finset.range n, Complex.exp (((Real.sqrt n)⁻¹ * t * dev x n i : ℝ) *
    Complex.I)) / n

theorem expansion (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n:ℂ) * (phi x n t - 1) - (-(moment2 x n : ℂ) * t^2 / 2)‖ ≤
      (Real.sqrt n)⁻¹ * (16 * |t|^3 * (avg (fun i => |x i|^3) n + |avg x n|^3)) := by
  let a := (Real.sqrt n)⁻¹ * t
  let p := fun i => 1 + ((a * dev x n i : ℝ):ℂ) * Complex.I -
    ((a * dev x n i : ℝ):ℂ)^2 / 2
  have zero : ∑ i ∈ Finset.range n, dev x n i = 0 := by
    simp only [dev,avg,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
    ring
  have eq : ∑ i ∈ Finset.range n, p i = n - (moment2 x n : ℂ) * t^2 / 2 := by
    have ha : (a:ℂ)^2 = (t:ℂ)^2 / n := by
      norm_cast
      rw [show a = (Real.sqrt n)⁻¹ * t from rfl, mul_pow,inv_pow, Real.sq_sqrt (by positivity)]
      ring
    simp only [p,Complex.ofReal_mul,mul_pow,ha,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.sum_mul,← Finset.mul_sum,
      ← Finset.sum_div,← Complex.ofReal_sum,zero,Complex.ofReal_zero,moment2,avg,Complex.ofReal_div,
      Complex.ofReal_natCast,← Complex.ofReal_pow]
    ring
  have pos : 0 < Real.sqrt n := by positivity
  calc
    _ = ‖∑ i ∈ Finset.range n, (Complex.exp (((a * dev x n i : ℝ):ℂ) * Complex.I) -
          p i)‖ := by
      rw [Finset.sum_sub_distrib,eq,phi,mul_sub,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (n:ℂ) ≠ 0)]
      congr 1
      unfold a
      ring
    _ ≤ ∑ i ∈ Finset.range n, 16 * |a|^3 * (|x i|^3 + |avg x n|^3) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (remainder (a * dev x n i)).trans
      rw [abs_mul,mul_pow]
      unfold dev
      nlinarith [mul_le_mul_of_nonneg_left (cubeBound (x i) (avg x n))
        (pow_nonneg (abs_nonneg a) 3)]
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,show |a| = (Real.sqrt n)⁻¹ * |t| by
          rw [show a = (Real.sqrt n)⁻¹ * t from rfl,abs_mul,abs_inv,abs_of_pos pos]]
      unfold avg
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring

/-- The conditional characteristic function of the normalized sum is
the nth power of the characteristic function for a single uniform index. -/
theorem empiricalLimit {x : ℕ → ℝ} {m v c : ℝ}
    (h1 : Tendsto (avg x) atTop (𝓝 m))
    (h2 : Tendsto (avg (fun i => x i ^ 2)) atTop (𝓝 v))
    (h3 : Tendsto (avg (fun i => |x i| ^ 3)) atTop (𝓝 c)) (t : ℝ) :
    Tendsto (fun n => phi x n t ^ n) atTop
      (𝓝 (Complex.exp (-((v-m^2:ℝ):ℂ) * t^2 / 2))) := by
  have tiny : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := tiny.mul ((h3.add (h1.abs.pow 3)).const_mul (16 * |t|^3))
  rw [zero_mul] at lim
  have err : Tendsto (fun n : ℕ => (n:ℂ) * (phi x n t - 1) -
      (-(moment2 x n : ℂ) * t^2 / 2)) atTop (𝓝 0) :=
    squeeze_zero_norm' (eventually_gt_atTop 0 |>.mono fun n hn => expansion x hn t) lim
  have var : Tendsto (moment2 x) atTop (𝓝 (v-m^2)) :=
    (h2.sub (h1.pow 2)).congr fun n => (sampleVariance x n).symm
  have law := err.add (((Complex.continuous_ofReal.continuousAt.tendsto.comp var).neg.mul_const
    ((t:ℂ)^2)).div_const 2)
  simp only [Function.comp_apply,sub_add_cancel,zero_add] at law
  simpa using Complex.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => phi x n t - 1) law

end
end CausalEconometrics.FrontDoor
