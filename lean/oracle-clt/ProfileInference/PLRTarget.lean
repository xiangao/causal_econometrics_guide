import ProfileInference.PLRVariance

/-! With binary treatment, the pooled partialling-out slope weights
conditional contrasts by treatment variance. Profiles with deterministic
treatment are allowed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.PLR
open Influence ATT CrossFit
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {x : Z → X}
variable (A Y : Regression μ x)

def information := ∫ z, product A A z ∂μ

def target := (∫ z, product A Y z ∂μ) / information A

def oracle (z : Z) := product A Y z - target A Y * product A A z

def weight (u : X) := A.m u * (1-A.m u)

omit [IsProbabilityMeasure μ] in
theorem weightUnit (u : X) : weight A u ∈ Set.Icc (0:ℝ) 1 := by
  unfold weight
  exact ⟨mul_nonneg (A.mean u).1 (sub_nonneg.mpr (A.mean u).2),
    (mul_le_of_le_one_right (A.mean u).1 (by linarith [(A.mean u).1])).trans (A.mean u).2⟩

theorem binaryInformation (bin : ∀ z, A.y z = 0 ∨ A.y z = 1) :
    information A = ∫ z, weight A (x z) ∂μ := by
  have ma := A.mm
  have mx := A.mx
  have h := A.orthogonal (fun u => 1-2*A.m u) (by fun_prop) (fun u => by
    rw [abs_le]; constructor <;> linarith [(A.mean u).1,(A.mean u).2])
  have eq (z) : (A.y z-A.m (x z))*(1-2*A.m (x z)) =
      product A A z - weight A (x z) := by
    unfold product residual weight
    rcases bin z with e|e <;> rw [e] <;> ring
  have iw : Integrable (fun z => weight A (x z)) μ :=
    unitIntegrable (by unfold weight; fun_prop) fun z => weightUnit A _
  simp_rw [eq] at h
  rw [integral_sub ((productLp A A).integrable (by norm_num)) iw,sub_eq_zero] at h
  exact h

/-- Only the marginal treated residual and the mixture identity are
needed in addition to the two regression moment conditions. -/
theorem weightedTarget (bin : ∀ z, A.y z = 0 ∨ A.y z = 1)
    (m₀ m₁ : X → ℝ) (mm : Measurable m₁) (unit : ∀ u, m₁ u ∈ Set.Icc (0:ℝ) 1)
    (mix : ∀ u, Y.m u = A.m u*m₁ u + (1-A.m u)*m₀ u)
    (treated : ∫ z, A.y z*(Y.y z-m₁ (x z)) ∂μ = 0) :
    target A Y = (∫ z, weight A (x z)*(m₁ (x z)-m₀ (x z)) ∂μ) /
      (∫ z, weight A (x z) ∂μ) := by
  unfold target
  rw [binaryInformation A bin]
  congr 1
  have zeroY := Y.orthogonal A.m A.mm (fun u => by
    rw [abs_of_nonneg (A.mean u).1]; exact (A.mean u).2)
  have zeroA := A.orthogonal (fun u => m₁ u - Y.m u) (mm.sub Y.mm)
    (fun u => probabilityGap (unit _) (Y.mean _))
  have ma := A.my
  have mp := A.mm
  have ml := Y.mm
  have my := Y.my
  have mx := A.mx
  have i₁ : Integrable (fun z => A.y z*(Y.y z-m₁ (x z))) μ :=
    (boundedLp (by fun_prop) (fun z => by
      rw [abs_mul,abs_of_nonneg (A.response z).1]
      exact (mul_le_of_le_one_right (A.response z).1
        (probabilityGap (Y.response z) (unit _))).trans (A.response z).2)).integrable (by norm_num)
  have i₂ : Integrable (fun z => (A.y z-A.m (x z))*(m₁ (x z)-Y.m (x z))) μ :=
    (residualLp A).integrable_mul
      (boundedLp ((mm.sub Y.mm).comp mx) (fun z => probabilityGap (unit (x z)) (Y.mean _)))
  have i₃ : Integrable (fun z => (Y.y z-Y.m (x z))*A.m (x z)) μ :=
    (residualLp Y).integrable_mul (boundedLp (mp.comp mx) (fun z => by
      simp only [abs_of_nonneg (A.mean _).1]; exact (A.mean _).2))
  have eq (z) : weight A (x z)*(m₁ (x z)-m₀ (x z)) =
      product A Y z - A.y z*(Y.y z-m₁ (x z)) -
      (A.y z-A.m (x z))*(m₁ (x z)-Y.m (x z)) + (Y.y z-Y.m (x z))*A.m (x z) := by
    unfold product residual weight
    rw [mix]
    ring
  simp_rw [eq]
  have i₀ := (productLp A Y).integrable (by norm_num)
  erw [integral_add ((i₀.sub i₁).sub i₂) i₃,integral_sub (i₀.sub i₁) i₂,integral_sub i₀ i₁,
    treated,zeroA,zeroY,sub_zero,sub_zero,add_zero]

end
end CausalEconometrics.PLR
