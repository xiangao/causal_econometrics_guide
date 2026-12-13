import ProfileInference.GatesInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

open Selection
variable {S τ : Z → ℝ} (A B : Tail μ S τ)

def fixed (z : Z) :=
  (B.mark z * S z - A.mark z * S z - effect A B * (B.mark z-A.mark z)) / (B.p-A.p)

def lower := (A.c-effect A B)/(B.p-A.p)
def upper := (effect A B-B.c)/(B.p-A.p)

def boundary (z : Z) := lower A B * A.mark z + upper A B * B.mark z

def extra (a b u v : ℝ) := u^2*a*(1-a) + v^2*b*(1-b) + 2*u*v*a*(1-b)

theorem fixedLp : MemLp (fixed A B) 2 μ := by
  have e := ((B.productLp.sub A.productLp).sub
    ((B.markLp.sub A.markLp).const_mul (effect A B))).mul_const (B.p-A.p)⁻¹
  simpa only [fixed,Pi.sub_apply,div_eq_mul_inv] using! e

theorem boundaryLp : MemLp (boundary A B) 2 μ :=
  (A.markLp.const_mul _).add (B.markLp.const_mul _)

theorem fixedMean (p : A.p < B.p) : ∫ z, fixed A B z ∂μ = 0 := by
  have b := B.productLp.integrable (by norm_num)
  have a := A.productLp.integrable (by norm_num)
  have ib := B.markLp.integrable (by norm_num)
  have ia := A.markLp.integrable (by norm_num)
  unfold fixed
  rw [integral_div]
  erw [integral_sub (b.sub a) ((ib.sub ia).const_mul (effect A B)),
    integral_sub b a,integral_const_mul,integral_sub ib ia,A.mass,B.mass,
    B.unbiased,A.unbiased,effect,div_mul_cancel₀ _ (sub_pos.mpr p).ne']
  simp only [Tail.target,sub_self,zero_div]

omit [IsProbabilityMeasure μ] in
theorem scoreSplit (z : Z) : score A B z = fixed A B z + boundary A B z -
    (lower A B * A.p + upper A B * B.p) := by
  unfold score Tail.influence Tail.oracle fixed boundary lower upper effect
  by_cases h : B.p-A.p = 0
  · simp [h]
  field_simp
  ring

theorem boundaryVar (nested : ∀ z, A.mark z ≤ B.mark z) :
    Var[boundary A B; μ] = extra A.p B.p (lower A B) (upper A B) := by
  have v (T : Tail μ S τ) : Var[T.mark; μ] = T.p - T.p^2 := by
    rw [variance_eq_sub T.markLp,T.mass]
    have e (z) : (T.mark^2) z = T.mark z := by
      rw [Pi.pow_apply]
      rcases T.binary z with l|l <;> rw [l] <;> norm_num
    simp only [e,T.mass]
  have c : cov[A.mark,B.mark; μ] = A.p-A.p*B.p := by
    rw [covariance_eq_sub A.markLp B.markLp,A.mass,B.mass]
    have e (z) : (A.mark * B.mark) z = A.mark z := by
      have h := nested z
      rw [Pi.mul_apply]
      rcases A.binary z with a|a <;> rcases B.binary z with b|b <;> simp [a,b] at h ⊢
      linarith only [h]
    simp only [e,A.mass]
  unfold boundary
  rw [variance_fun_add (A.markLp.const_mul _) (B.markLp.const_mul _),
    variance_const_mul,variance_const_mul,covariance_const_mul_left,
    covariance_const_mul_right,v,v,c]
  unfold extra
  ring

theorem orthogonal (p : A.p < B.p) (nested : ∀ z, A.mark z ≤ B.mark z) :
    cov[fixed A B,boundary A B; μ] = 0 := by
  rw [covariance_eq_sub (fixedLp A B) (boundaryLp A B),fixedMean A B p]
  have e (z) : (fixed A B * boundary A B) z = upper A B * fixed A B z := by
    have h := nested z
    rw [Pi.mul_apply,fixed,boundary]
    rcases A.binary z with a|a <;> rcases B.binary z with b|b <;>
      simp [a,b] at h ⊢ <;> linarith only [h]
  simp only [e,integral_const_mul,fixedMean A B p,mul_zero,zero_mul,sub_zero]

/-- The usual fixed-group influence function misses the boundary contribution
for a population group defined by quantiles of the ranking variable. -/
theorem varianceGap (p : A.p < B.p) (nested : ∀ z, A.mark z ≤ B.mark z) :
    Var[score A B; μ] = Var[fixed A B; μ] +
      extra A.p B.p (lower A B) (upper A B) := by
  rw [funext (scoreSplit A B)]
  erw [variance_sub_const
    ((fixedLp A B).add (boundaryLp A B)).aestronglyMeasurable,
    variance_add (fixedLp A B) (boundaryLp A B),
    orthogonal A B p nested,boundaryVar A B nested,mul_zero,add_zero]

theorem extraNonneg {a b u v : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (sign : 0 ≤ u*v) : 0 ≤ extra a b u v := by
  have b0 := ha.trans hab
  have a1 := sub_nonneg.mpr (hab.trans hb)
  have b1 := sub_nonneg.mpr hb
  unfold extra
  rw [mul_assoc 2 u v]
  positivity

/-- For τ uniform on [1,3] both coefficients are −1. The last
case uses the difference of the two extreme groups' boundary terms. -/
theorem quintileTerms :
    extra 0 (1/5) (-1) (-1) = 4/25 ∧
    extra (1/5) (2/5) (-1) (-1) = 16/25 ∧
    extra (2/5) (3/5) (-1) (-1) = 4/5 ∧
    extra (3/5) (4/5) (-1) (-1) = 16/25 ∧
    extra (4/5) 1 (-1) (-1) = 4/25 ∧
    extra (1/5) (4/5) 1 (-1) = 6/25 := by norm_num [extra]

end
end CausalEconometrics.Gates
