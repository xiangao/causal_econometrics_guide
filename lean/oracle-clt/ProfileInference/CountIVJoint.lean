import ProfileInference.CountIVFit

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

/- A and B are the untreated and treated parts of the Z moment.
C and D are the analogous parts of the X moment. Each depends on
the candidate coefficient of X. -/
variable (A B C D : ℝ → ℝ)

def det (x : ℝ) := A x * D x - B x * C x

def solves (x a : ℝ) :=
  A x + exp (-a)*B x = 0 ∧ C x + exp (-a)*D x = 0

theorem necessary {x a : ℝ} (h : solves A B C D x a) :
    det A B C D x = 0 := by
  unfold det
  linear_combination D x * h.1 - B x * h.2

theorem recover {x : ℝ} (zero : det A B C D x = 0)
    (den : B x ≠ 0) (pos : 0 < -A x / B x) :
    solves A B C D x (-log (-A x / B x)) := by
  rw [solves,neg_neg,exp_log pos]
  unfold det at zero
  constructor
  · field_simp; ring
  · field_simp; linarith

theorem only {l u x y a b : ℝ} (hx : x ∈ Set.Icc l u) (hy : y ∈ Set.Icc l u)
    (inc : StrictMonoOn (det A B C D) (Set.Icc l u))
    (ha : solves A B C D x a) (hb : solves A B C D y b) (den : B x ≠ 0) :
    x = y ∧ a = b := by
  have eq := inc.injOn hx hy
    ((necessary A B C D ha).trans (necessary A B C D hb).symm)
  subst y
  have p : exp (-a) * B x = exp (-b) * B x := by linarith [ha.1,hb.1]
  exact ⟨rfl,neg_injective (exp_injective (mul_right_cancel₀ den p))⟩

theorem increasing {l u : ℝ} (slope : ℝ → ℝ)
    (deriv : ∀ t, HasDerivAt (det A B C D) (slope t) t)
    (pos : ∀ t ∈ Set.Icc l u, 0 < slope t) :
    StrictMonoOn (det A B C D) (Set.Icc l u) := by
  intro x hx y hy lt
  have c := continuous_iff_continuousAt.mpr fun t => (deriv t).continuousAt
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ _ lt c.continuousOn
    (fun t _ => deriv t)
  have v := pos t ⟨hx.1.trans ht.1.le,ht.2.le.trans hy.2⟩
  rw [e] at v
  exact sub_pos.mp (by simpa using (lt_div_iff₀ (sub_pos.mpr lt)).mp v)

theorem productBound (a b x y e f : ℝ) (hx : |x-a| ≤ e) (hy : |y-b| ≤ f) :
    |x*y-a*b| ≤ |a| * f + e*(|b|+f) := by
  rw [show x*y-a*b = a*(y-b)+(x-a)*y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h : |y| ≤ |b|+f := by linarith [abs_sub_abs_le_abs_sub y b]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    (mul_le_mul hx h (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem expBound (x c t h : ℝ) (cell : |t-c| ≤ h) :
    |exp (-t*x)-exp (-c*x)| ≤ exp (-c*x)*(exp (h*|x|)-1) := by
  have p : |-(t-c)*x| ≤ h*|x| := by
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right cell (abs_nonneg _)
  have z := (abs_le.mp p)
  have lo := exp_le_exp.mpr z.2
  have hi := exp_le_exp.mpr (neg_le.mp z.1)
  have q : |exp (-(t-c)*x)-1| ≤ exp (h*|x|)-1 := by
    apply abs_le.mpr
    constructor
    · linarith [add_one_le_exp (-(t-c)*x),add_one_le_exp (-(-(t-c)*x))]
    · linarith
  rw [show -t*x = -c*x + -(t-c)*x by ring,exp_add,← mul_sub_one,abs_mul,
    abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left q (exp_pos _).le

end
end CausalEconometrics.CountIV
