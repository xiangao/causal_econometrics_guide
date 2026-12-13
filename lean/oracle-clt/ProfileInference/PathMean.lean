import ProfileInference.PathScore
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Construct a new conditional mean from each tilted control law.
Neither finite support nor smooth dependence of the regression on the
path parameter is assumed. -/
open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [mZ : MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ} {H : Population X μ δ}
  {w s : Z → ℝ} {g : X → ℝ}

theorem conditionalMean (ν : Measure Z) [IsFiniteMeasure ν] (x : Z → X)
    (mx : Measurable x) (y : Z → ℝ) (my : Measurable y)
    (uy : ∀ z, y z ∈ Set.Icc (0:ℝ) 1) :
    ∃ m : X → ℝ, Measurable m ∧ (∀ u, m u ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ b : X → ℝ, Test b → ∫ z, (y z - m (x z))*b (x z) ∂ν = 0 := by
  let M := MeasurableSpace.comap x (inferInstance : MeasurableSpace X)
  let : MeasurableSpace Z := mZ
  have le : M ≤ (inferInstance : MeasurableSpace Z) := measurable_iff_comap_le.mp mx
  have sm : StronglyMeasurable[M] ν[y | M] := stronglyMeasurable_condExp
  obtain ⟨f,mf,eq⟩ := Measurable.exists_eq_measurable_comp (f := x) sm.measurable
  let m := fun u => max 0 (min (f u) 1)
  have mm : Measurable m := by unfold m; fun_prop
  have um (u) : m u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have ty := testUnit my uy
  have hi := condExp_mono (m := M) (ty.int (ν := ν)) (integrable_const (1:ℝ))
    (Eventually.of_forall fun z => (uy z).2)
  rw [condExp_const le] at hi
  have lo : 0 ≤ᵐ[ν] ν[y | M] := condExp_nonneg (Eventually.of_forall fun z => (uy z).1)
  have ae : ν[y | M] =ᵐ[ν] m ∘ x := by
    rw [eq] at hi lo ⊢
    filter_upwards [hi,lo] with z hz lz
    exact (show max 0 (min (f (x z)) 1) = f (x z) by
      exact (congrArg (max (0:ℝ)) (min_eq_left hz)).trans (max_eq_right lz)).symm
  refine ⟨m,mm,um,fun b hb => ?_⟩
  have bx := hb.comp mx
  have sb : StronglyMeasurable[M] (b ∘ x) :=
    (hb.meas.comp (show Measurable[M] x from Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have out := condExp_mul_of_stronglyMeasurable_right (μ := ν) (f := y)
    sb (ty.mul bx).int ty.int
  simp_rw [sub_mul]
  rw [integral_sub (ty.mul bx).int (((testUnit mm um).comp mx).mul bx).int, sub_eq_zero]
  change (∫ z, (y * (b ∘ x)) z ∂ν) = _
  rw [← integral_condExp le]
  apply integral_congr_ae
  filter_upwards [out,ae] with z hz az
  rw [hz,Pi.mul_apply,az]; rfl

theorem armTest (H : Population X μ δ) : Test H.a := testUnit H.ma H.unitTreatment

theorem outcomeTest (H : Population X μ δ) : Test H.y := testUnit H.my H.unit

theorem controlTest (H : Population X μ δ) : Test (fun z => 1-H.a z) :=
  (testConst 1).sub (armTest H)

structure Regression (H : Population X μ δ) (w : Z → ℝ) (g : X → ℝ) : Prop where
  meas : Measurable g
  unit : ∀ u, g u ∈ Set.Icc (0:ℝ) 1
  eq : ∀ b : X → ℝ, Test b →
    ∫ z, w z*((1-H.a z)*(H.y z-g (H.x z))*b (H.x z)) ∂μ = 0

variable [IsProbabilityMeasure μ]

theorem regressionExists (H : Population X μ δ) (hw : Test w) (nw : ∀ z, 0 < w z) :
    ∃ g, Regression H w g := by
  let d := fun z => w z*(1-H.a z)
  have td : Test d := hw.mul (controlTest H)
  have nn (z) : 0 ≤ d z := mul_nonneg (nw z).le (sub_nonneg.mpr (H.unitTreatment z).2)
  let ν := μ.withDensity fun z => ENNReal.ofReal (d z)
  have : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [densityMass td nn]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨m,mm,um,hm⟩ := conditionalMean ν H.x H.mx H.y H.my H.unit
  refine ⟨m,mm,um,fun b hb => ?_⟩
  have h := hm b hb
  unfold ν at h
  rw [densityIntegral td nn] at h
  simpa only [d,mul_assoc] using h

open Classical in
def fit (H : Population X μ δ) (w : Z → ℝ) : X → ℝ :=
  if e : ∃ g, Regression H w g then e.choose else H.m

theorem fitSpec (H : Population X μ δ) (hw : Test w) (nw : ∀ z, 0 < w z) :
    Regression H w (fit H w) := by
  have e := regressionExists H hw nw
  unfold fit
  rw [dite_eq_left e]
  exact e.choose_spec

end
end CausalEconometrics.Efficiency
