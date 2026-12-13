import ProfileInference.JointInterval

/-! Chapter 8, equation 7. Analyze products of two residuals. Using
the treatment twice also covers the estimated negative Jacobian. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.PLR
open Influence ATT CrossFit
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {x : Z → X}

structure Regression (μ : Measure Z) (x : Z → X) where
  y : Z → ℝ
  m : X → ℝ
  mx : Measurable x
  my : Measurable y
  mm : Measurable m
  response : ∀ z, y z ∈ Set.Icc (0:ℝ) 1
  mean : ∀ u, m u ∈ Set.Icc (0:ℝ) 1
  orthogonal : ∀ g : X → ℝ, Measurable g → (∀ u, |g u| ≤ 1) →
    ∫ z, (y z - m (x z))*g (x z) ∂μ = 0

def residual (R : Regression μ x) (z : Z) := R.y z - R.m (x z)

def product (A Y : Regression μ x) (z : Z) := residual A z * residual Y z

def mse (R : Regression μ x) (q : X → ℝ) := ∫ z, (q (x z) - R.m (x z))^2 ∂μ

def working (A Y : Regression μ x) (q f : X → ℝ) (z : Z) :=
  (A.y z - q (x z))*(Y.y z - f (x z))

def change (A Y : Regression μ x) (q f : X → ℝ) (z : Z) :=
  working A Y q f z - product A Y z

structure Fit (q : X → ℝ) : Prop where
  meas : Measurable q
  unit : ∀ u, q u ∈ Set.Icc (0:ℝ) 1

variable (A Y : Regression μ x) {q f : X → ℝ}

omit [IsProbabilityMeasure μ] in
theorem productMeas : Measurable (product A Y) :=
  (A.my.sub (A.mm.comp A.mx)).mul (Y.my.sub (Y.mm.comp Y.mx))

theorem boundedLp {v : Z → ℝ} (mv : Measurable v) (hv : ∀ z, |v z| ≤ 1) :
    MemLp v 2 μ := by
  apply MemLp.of_bound mv.aestronglyMeasurable 1
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact hv z

theorem residualLp : MemLp (residual A) 2 μ :=
  boundedLp (A.my.sub (A.mm.comp A.mx)) fun z => probabilityGap (A.response z) (A.mean _)

theorem productLp : MemLp (product A Y) 2 μ := by
  apply boundedLp (productMeas A Y)
  intro z
  rw [product,abs_mul]
  simpa only [one_mul,residual] using mul_le_mul
    (probabilityGap (A.response z) (A.mean (x z))) (probabilityGap (Y.response z) (Y.mean (x z)))
    (abs_nonneg _) zero_le_one

theorem errorLp (hq : Fit q) :
    MemLp (fun z => q (x z) - A.m (x z)) 2 μ :=
  boundedLp ((hq.meas.sub A.mm).comp A.mx) fun z => probabilityGap (hq.unit (x z)) (A.mean (x z))

theorem changeLp (hq : Fit q) (hf : Fit f) : MemLp (change A Y q f) 2 μ := by
  have w : MemLp (working A Y q f) 2 μ := by
    apply boundedLp ((A.my.sub (hq.meas.comp A.mx)).mul (Y.my.sub (hf.meas.comp Y.mx)))
    intro z
    change |(A.y z-q (x z))*(Y.y z-f (x z))| ≤ 1
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul
      (probabilityGap (A.response z) (hq.unit (x z))) (probabilityGap (Y.response z) (hf.unit (x z)))
      (abs_nonneg _) zero_le_one
  exact w.sub (productLp A Y)

theorem productDrift (hq : Fit q) (hf : Fit f) :
    ∫ z, change A Y q f z ∂μ =
      ∫ z, (q (x z)-A.m (x z))*(f (x z)-Y.m (x z)) ∂μ := by
  let e := fun z => q (x z)-A.m (x z)
  let g := fun z => f (x z)-Y.m (x z)
  have eq (z) : change A Y q f z = e z*g z - residual A z*g z - residual Y z*e z := by
    unfold change working product residual
    dsimp [e,g]
    ring
  have ie : MemLp e 2 μ := errorLp A hq
  have ig : MemLp g 2 μ := errorLp Y hf
  have i₀ := ie.integrable_mul ig
  have i₁ := (residualLp A).integrable_mul ig
  have i₂ := (residualLp Y).integrable_mul ie
  have h₁ := A.orthogonal (fun u => f u-Y.m u) (hf.meas.sub Y.mm)
    (fun u => probabilityGap (hf.unit _) (Y.mean _))
  have h₂ := Y.orthogonal (fun u => q u-A.m u) (hq.meas.sub A.mm)
    (fun u => probabilityGap (hq.unit _) (A.mean _))
  simp_rw [eq]
  erw [integral_sub (i₀.sub i₁) i₂,integral_sub i₀ i₁,h₁,h₂,sub_zero,sub_zero]
  rfl

theorem productBias (hq : Fit q) (hf : Fit f) :
    |∫ z, change A Y q f z ∂μ| ≤ Real.sqrt (mse A q)*Real.sqrt (mse Y f) := by
  rw [productDrift A Y hq hf,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((errorLp A hq).norm.integrable_mul
    (errorLp Y hf).norm) (Eventually.of_forall fun z => by simp [norm_mul])).trans
  have cs := integral_mul_norm_le_Lp_mul_Lq
    (f := fun z => q (x z)-A.m (x z)) (g := fun z => f (x z)-Y.m (x z))
    Real.HolderConjugate.two_two (by simpa using errorLp A hq) (by simpa using errorLp Y hf)
  simpa only [Pi.mul_apply,Real.rpow_two,Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow,mse] using cs

theorem productRisk (hq : Fit q) (hf : Fit f) :
    (∫ z, (change A Y q f z)^2 ∂μ) ≤ 2*(mse A q + mse Y f) := by
  have h (z) : (change A Y q f z)^2 ≤
      2*((q (x z)-A.m (x z))^2 + (f (x z)-Y.m (x z))^2) := by
    let a := (q (x z)-A.m (x z))*(Y.y z-f (x z))
    let b := (f (x z)-Y.m (x z))*(A.y z-A.m (x z))
    have eq : change A Y q f z = -(a+b) := by
      dsimp [a,b,change,working,product,residual]
      ring
    have le (u v : ℝ) (hv : |v| ≤ 1) : (u*v)^2 ≤ u^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hv 2)
    rw [eq,neg_sq]
    have ha : a^2 ≤ (q (x z)-A.m (x z))^2 := le _ _ (probabilityGap (Y.response z) (hf.unit _))
    have hb : b^2 ≤ (f (x z)-Y.m (x z))^2 := le _ _ (probabilityGap (A.response z) (A.mean _))
    nlinarith only [ha,hb,sq_nonneg (a-b)]
  have i := (errorLp A hq).integrable_sq
  have j := (errorLp Y hf).integrable_sq
  refine (integral_mono (changeLp A Y hq hf).integrable_sq ((i.add j).const_mul 2) h).trans ?_
  erw [integral_const_mul, integral_add i j]
  exact le_rfl

end
end CausalEconometrics.PLR
