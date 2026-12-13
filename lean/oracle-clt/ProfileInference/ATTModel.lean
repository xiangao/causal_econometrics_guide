import ProfileInference.ATTProfile

/-! Test function formulation of conditional means on a general profile space. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ}

/-- The two moment equations specify the propensity and the conditional mean
among controls. No regression for the treated outcome is needed. -/
structure Population (X : Type*) [MeasurableSpace X] (μ : Measure Z) (δ : ℝ) where
  x : Z → X
  a : Z → ℝ
  y : Z → ℝ
  p : X → ℝ
  m : X → ℝ
  mx : Measurable x
  ma : Measurable a
  my : Measurable y
  mp : Measurable p
  mm : Measurable m
  pos : 0 < δ
  binary : ∀ z, a z = 0 ∨ a z = 1
  unit : ∀ z, y z ∈ Set.Icc (0:ℝ) 1
  prob : ∀ x, p x ∈ Set.Icc (0:ℝ) 1
  mean : ∀ x, m x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ x, δ ≤ 1-p x
  treatment : ∀ g : X → ℝ, Measurable g → Integrable (g ∘ x) μ →
    ∫ z, (a z - p (x z))*g (x z) ∂μ = 0
  control : ∀ g : X → ℝ, Measurable g → Integrable (g ∘ x) μ →
    ∫ z, (1-a z)*(y z - m (x z))*g (x z) ∂μ = 0

namespace Population

variable (H : Population X μ δ)

def diff (q f : X → ℝ) (z : Z) :=
  change (H.a z) (H.y z) (H.p (H.x z)) (H.m (H.x z)) (q (H.x z)) (f (H.x z))

def mse (g : X → ℝ) := ∫ z, g (H.x z)^2 ∂μ

structure Fit (q f : X → ℝ) : Prop where
  mq : Measurable q
  mf : Measurable f
  prob : ∀ x, q x ∈ Set.Icc (0:ℝ) 1
  overlap : ∀ x, δ ≤ 1-q x
  moment : MemLp ((H.m - f) ∘ H.x) 2 μ

attribute [local fun_prop] Population.mx Population.ma Population.my Population.mp Population.mm

theorem measurableDiff {q f : X → ℝ} (mq : Measurable q) (mf : Measurable f) :
    Measurable (H.diff q f) := by
  unfold diff change numerator
  fun_prop

theorem testTerms (d : Z → ℝ) (u v : X → ℝ) (mu : Measurable u) (mv : Measurable v)
    (hd : Integrable d μ) (hu : Integrable (u ∘ H.x) μ) (hv : Integrable (v ∘ H.x) μ) :
    let G := fun z => d z + (H.a z - H.p (H.x z))*u (H.x z) +
      (1-H.a z)*(H.y z - H.m (H.x z))*v (H.x z)
    Integrable G μ ∧ (∫ z, G z ∂μ) = ∫ z, d z ∂μ := by
  intro G
  have t : Integrable (fun z => (H.a z - H.p (H.x z))*u (H.x z)) μ := by
    apply hu.bdd_mul (c := 1) (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact probabilityGap (by rcases H.binary z with e|e <;> simp [e]) (H.prob _)
  have c : Integrable (fun z => (1-H.a z)*(H.y z - H.m (H.x z))*v (H.x z)) μ := by
    apply hv.bdd_mul (c := 1) (by fun_prop)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    rcases H.binary z with e|e
    · simpa [e] using probabilityGap (H.unit z) (H.mean (H.x z))
    · simp [e]
  refine ⟨(hd.add t).add c,?_⟩
  dsimp [G]
  erw [integral_add (hd.add t) c,integral_add hd t,H.treatment u mu hu,H.control v mv hv]
  ring

variable {H} {q f : X → ℝ}

theorem Fit.meanLp (h : H.Fit q f) :
    MemLp (fun z => meanWeight (H.m (H.x z)) (q (H.x z)) (f (H.x z))) 2 μ := by
  have mq := h.mq
  have mf := h.mf
  apply (h.moment.norm.const_mul δ⁻¹).mono'
    (by apply Measurable.aestronglyMeasurable; unfold meanWeight; fun_prop)
  filter_upwards with z
  simpa only [meanWeight,Real.norm_eq_abs,Function.comp_apply,Pi.sub_apply] using
    weightBound (x := H.m (H.x z) - f (H.x z)) H.pos (h.overlap (H.x z))

variable [IsProbabilityMeasure μ]

theorem Fit.propLp (h : H.Fit q f) : MemLp ((H.p - q) ∘ H.x) 2 μ := by
  have mq := h.mq
  apply MemLp.of_bound ((H.mp.sub mq).comp H.mx).aestronglyMeasurable 1
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact probabilityGap (H.prob _) (h.prob _)

theorem Fit.oddsLp (h : H.Fit q f) :
    MemLp (fun z => oddsError (H.p (H.x z)) (q (H.x z))) 2 μ := by
  have mq := h.mq
  apply (h.propLp.norm.const_mul (δ*δ)⁻¹).mono'
    (by apply Measurable.aestronglyMeasurable; unfold oddsError; fun_prop)
  filter_upwards with z
  simp only [oddsError,Real.norm_eq_abs,Function.comp_apply,Pi.sub_apply]
  exact weightBound (mul_pos H.pos H.pos)
    (mul_le_mul (h.overlap _) (H.overlap _) H.pos.le (H.pos.trans_le (h.overlap _)).le)

end Population
end
end CausalEconometrics.ATT
