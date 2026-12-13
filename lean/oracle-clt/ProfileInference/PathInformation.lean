import ProfileInference.PathRegular

/-! A gradient on bounded density paths. We prove uniqueness among
centered integrable representatives, including unbounded ones, and
exhibit a path attaining the maximum information ratio. -/
open MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace CausalEconometrics.Efficiency
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
  {f g s : Z → ℝ} {T V : (Z → ℝ) → ℝ}

def Represents (μ : Measure Z) (T : (Z → ℝ) → ℝ) (f : Z → ℝ) :=
  ∀ s : Z → ℝ, Score μ s →
    HasDerivAt (fun t => T (tilt s t)) (∫ z, s z*f z ∂μ) 0

structure Gradient (μ : Measure Z) (T : (Z → ℝ) → ℝ) (f : Z → ℝ) : Prop
    extends Score μ f where
  derivative : Represents μ T f

def ratios (μ : Measure Z) (T : (Z → ℝ) → ℝ) : Set ℝ :=
  {r | ∃ s : Z → ℝ, Score μ s ∧ DQM μ s ∧
    (∀ᶠ t in 𝓝 (0:ℝ), (∀ z, 0 < tilt s t z) ∧
      IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (tilt s t z)))) ∧
    0 < (∫ z, s z ^ 2 ∂μ) ∧ ∃ d : ℝ,
    HasDerivAt (fun t => T (tilt s t)) d 0 ∧ r = d^2 / (∫ z, s z ^ 2 ∂μ)}

variable [IsProbabilityMeasure μ]

theorem Test.centered (hf : Test f) :
    Score μ (fun z => f z - ∫ u, f u ∂μ) := by
  refine ⟨hf.sub (testConst _),?_⟩
  rw [integral_sub hf.int (integrable_const _)]
  simp

omit [IsProbabilityMeasure μ] in
theorem Score.variance (hf : Score μ f) : Var[f; μ] = ∫ z, f z ^ 2 ∂μ := by
  simp only [variance_eq_integral hf.meas.aemeasurable,hf.center,sub_zero]

theorem Gradient.sub (hf : Gradient μ T f) (hg : Gradient μ V g) :
    Gradient μ (fun w => T w-V w) (fun z => f z-g z) := by
  refine ⟨⟨hf.toTest.sub hg.toTest,?_⟩,fun s hs => ?_⟩
  · rw [integral_sub hf.int hg.int,hf.center,hg.center,sub_zero]
  simp_rw [mul_sub]
  rw [integral_sub (hs.mul hf.toTest).int (hs.mul hg.toTest).int]
  exact (hf.derivative s hs).sub (hg.derivative s hs)

/-- Equality on the centered sign of the difference suffices. -/
theorem Gradient.unique (hf : Gradient μ T f) (hg : Represents μ T g)
    (mg : Measurable g) (ig : Integrable g μ) (cg : ∫ z, g z ∂μ = 0) :
    f =ᵐ[μ] g := by
  let v := fun z => if g z ≤ f z then (1:ℝ) else -1
  have tv : Test v := ⟨Measurable.ite (measurableSet_le mg hf.meas) measurable_const
    measurable_const, 1, zero_lt_one, fun z => by unfold v; split <;> norm_num⟩
  let c := ∫ z, v z ∂μ
  let s := fun z => v z-c
  have hs : Score μ s := tv.centered
  have a := (hf.derivative s hs).unique (hg s hs)
  have i : Integrable (fun z => s z*g z) μ := by
    obtain ⟨M,_,b⟩ := hs.bound
    exact ig.bdd_mul (c := M) hs.meas.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using b z)
  have e (z : Z) : |f z-g z| = (s z*f z - s z*g z) + c*(f z-g z) := by
    unfold s v
    split
    · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rename_i h; rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
  have zero : ∫ z, |f z-g z| ∂μ = 0 := by
    simp_rw [e]
    erw [integral_add ((hs.mul hf.toTest).int.sub i) ((hf.int.sub ig).const_mul c),
      integral_sub (hs.mul hf.toTest).int i,integral_const_mul,integral_sub hf.int ig,
      a,hf.center,cg]
    ring
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
    (hf.int.sub ig).abs).mp zero
  filter_upwards [ae] with z hz
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

theorem Test.square (h : Test f) : Integrable (fun z => f z^2) μ := by
  simpa only [sq] using (h.mul h).int (ν := μ)

private theorem informationInequality (hs : Test s) (hf : Test f)
    (p : 0 < ∫ z, s z^2 ∂μ) :
    (∫ z, s z*f z ∂μ)^2 / (∫ z, s z^2 ∂μ) ≤ ∫ z, f z^2 ∂μ := by
  let d := ∫ z, s z*f z ∂μ
  let v := ∫ z, s z^2 ∂μ
  let a := d/v
  have nn : 0 ≤ ∫ z, (f z^2-2*a*(s z*f z)) + a^2*s z^2 ∂μ := by
    apply integral_nonneg
    intro z
    change 0 ≤ (f z^2-2*a*(s z*f z)) + a^2*s z^2
    nlinarith [sq_nonneg (f z-a*s z)]
  erw [integral_add (hf.square.sub ((hs.mul hf).int.const_mul (2*a))) (hs.square.const_mul _),
    integral_sub hf.square ((hs.mul hf).int.const_mul _),integral_const_mul,integral_const_mul] at nn
  change 0 ≤ (∫ z, f z^2 ∂μ) - 2*a*d + a^2*v at nn
  change d^2/v ≤ _
  have hv : 0 < v := p
  have eq : 2*a*d-a^2*v = d^2/v := by unfold a; field_simp; ring
  linarith only [nn,eq]

theorem Gradient.sharp (hf : Gradient μ T f) (pos : 0 < Var[f; μ]) :
    IsGreatest (ratios μ T) (Var[f; μ]) := by
  rw [hf.toScore.variance] at pos ⊢
  constructor
  · refine ⟨f,hf.toScore,hf.toScore.dqm,hf.toScore.law,pos,_,hf.derivative f hf.toScore,?_⟩
    simp_rw [← sq]
    field_simp
  · rintro r ⟨s,hs,_,_,p,d,hd,rfl⟩
    rw [hd.unique (hf.derivative s hs)]
    exact informationInequality hs.toTest hf.toTest p

end
end CausalEconometrics.Efficiency
