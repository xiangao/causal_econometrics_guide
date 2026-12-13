import ProfileInference.GatesInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

/-- Law for one treatment arm. The last two moments characterize the
propensity and the conditional outcome regression on that arm. -/
structure Arm (μ : Measure Z) (x : Z → X) (d y : Z → ℝ) where
  p : X → ℝ
  m : X → ℝ
  mx : Measurable x
  md : Measurable d
  my : Measurable y
  mp : Measurable p
  mm : Measurable m
  binary : ∀ z, d z = 0 ∨ d z = 1
  prob : ∀ u, p u ∈ Set.Icc (0:ℝ) 1
  outcome : MemLp y 2 μ
  mean : MemLp (m ∘ x) 2 μ
  assign : ∀ g : X → ℝ, Measurable g → MemLp (g ∘ x) 2 μ →
    ∫ z, g (x z)*(d z-p (x z)) ∂μ = 0
  residual : ∀ g : X → ℝ, Measurable g → MemLp (g ∘ x) 2 μ →
    ∫ z, g (x z)*(d z*(y z-m (x z))) ∂μ = 0

/-- Fitted arm regression and inverse probability weight, frozen at training. -/
structure Fit (μ : Measure Z) (x : Z → X) where
  f : X → ℝ
  w : X → ℝ
  mf : Measurable f
  mw : Measurable w
  lp : MemLp (f ∘ x) 2 μ
  bound : ∃ C : ℝ, ∀ u, |w u| ≤ C

omit [IsProbabilityMeasure μ] in
theorem boundedMul {b g : Z → ℝ} {C : ℝ} (mb : Measurable b)
    (bound : ∀ z, |b z| ≤ C) (h : MemLp g 2 μ) :
    MemLp (fun z => b z * g z) 2 μ := by
  apply (h.const_mul C).mono (mb.aestronglyMeasurable.mul h.aestronglyMeasurable)
  filter_upwards with z
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right ((bound z).trans (le_abs_self _)) (abs_nonneg _)

variable (A : Arm μ x d y) (F : Fit μ x)
namespace Arm

def score (_A : Arm μ x d y) (F : Fit μ x) (z : Z) :=
  F.f (x z) + F.w (x z)*(d z*(y z-F.f (x z)))

def bias (u : X) := (1-A.p u*F.w u)*(F.f u-A.m u)

def target (u : X) := A.m u + A.bias F u

def Correct := (∀ u, A.p u*F.w u = 1) ∨ F.f = A.m

attribute [local fun_prop] Arm.mx Arm.md Arm.my Arm.mp Arm.mm Fit.mf Fit.mw

omit [IsProbabilityMeasure μ] in
theorem exactTarget (h : A.Correct F) : A.target F = A.m := by
  funext u
  rcases h with e|e <;> simp [target,bias,e]

include A in
omit [IsProbabilityMeasure μ] in
theorem dUnit (z : Z) : |d z| ≤ 1 := by rcases A.binary z with h|h <;> simp [h]

omit [IsProbabilityMeasure μ] in
theorem measurable : Measurable (A.score F) := by
  have mx := A.mx
  have md := A.md
  have my := A.my
  unfold score; fun_prop

omit [IsProbabilityMeasure μ] in
theorem square : MemLp (A.score F) 2 μ := by
  obtain ⟨C,h⟩ := F.bound
  exact F.lp.add (boundedMul (F.mw.comp A.mx) (fun z => h (x z))
    (boundedMul A.md A.dUnit (A.outcome.sub F.lp)))

omit [IsProbabilityMeasure μ] in
theorem targetLp : MemLp (A.target F ∘ x) 2 μ := by
  obtain ⟨C,h⟩ := F.bound
  have mx := A.mx
  refine A.mean.add (boundedMul (b := fun z => 1-A.p (x z)*F.w (x z)) (C := 1+C)
    (by fun_prop) ?_ (F.lp.sub A.mean))
  intro z
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_mul]
  have p := A.prob (x z)
  rw [abs_of_nonneg p.1]
  exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) p.2).trans (h _))

end Arm

end
end CausalEconometrics.Holdout
