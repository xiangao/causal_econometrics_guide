import ProfileInference.IRMInterval
import ProfileInference.PLRInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

def predict (x : I → Z → ℝ) (b : I → ℝ) (z : Z) := ∑ j, x j z * b j

def gram (μ : Measure Z) (x : I → Z → ℝ) : Matrix I I ℝ :=
  Matrix.of fun j k => ∫ z, x j z * x k z ∂μ

/-- Chapter 9, equation 5. Columns can include a constant. The score
and outcome need not be bounded. Full rank is a population condition. -/
structure Model (μ : Measure Z) (I : Type*) [Fintype I] [DecidableEq I] where
  x : I → Z → ℝ
  score : Z → ℝ
  b : I → ℝ
  mx : ∀ j, Measurable (x j)
  unit : ∀ j z, |x j z| ≤ 1
  ms : Measurable score
  moment : MemLp (fun z => score z - predict x b z) 2 μ
  normal : ∀ j, ∫ z, x j z * (score z - predict x b z) ∂μ = 0
  rank : (gram μ x).det ≠ 0

namespace Model
variable (M : Model μ I)

def residual (z : Z) := M.score z - predict M.x M.b z
def component (k : I) (z : Z) := M.x k z * M.residual z
def weight (B : Matrix I I ℝ) (j : I) (z : Z) := ∑ k, B j k * M.x k z
def influence (j : I) (z : Z) := M.weight (gram μ M.x)⁻¹ j z * M.residual z

omit [IsProbabilityMeasure μ] in
theorem mr : Measurable M.residual := by
  have mx := M.mx
  have ms := M.ms
  unfold residual predict
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem mc (k : I) : Measurable (M.component k) := (M.mx k).mul M.mr

omit [IsProbabilityMeasure μ] in
theorem componentLp (k : I) : MemLp (M.component k) 2 μ := by
  apply M.moment.mono (M.mc k).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,component,abs_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (M.unit k z)

omit [IsProbabilityMeasure μ] in
theorem influenceSum (j : I) (z : Z) :
    M.influence j z = ∑ k, (gram μ M.x)⁻¹ j k * M.component k z := by
  simp only [influence,weight,component,Finset.sum_mul,mul_assoc]

omit [IsProbabilityMeasure μ] in
theorem mi (j : I) : Measurable (M.influence j) := by
  have mx := M.mx
  have mr := M.mr
  unfold influence weight
  fun_prop

omit [IsProbabilityMeasure μ] in
theorem influenceLp (j : I) : MemLp (M.influence j) 2 μ := by
  rw [funext (M.influenceSum j)]
  exact memLp_finsetSum _ (fun k _ => (M.componentLp k).const_mul _)

theorem center (j : I) : ∫ z, M.influence j z ∂μ = 0 := by
  simp only [influenceSum]
  rw [integral_finsetSum _ (fun k _ =>
    ((M.componentLp k).const_mul _).integrable (by norm_num))]
  apply Finset.sum_eq_zero
  intro k _
  rw [integral_const_mul,show ∫ z, M.component k z ∂μ = 0 from M.normal k,mul_zero]

def delta (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (t : Ω) :=
  F n i t - M.score (U i t)

def shift (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (k : I) (n : ℕ) (t : Ω) :=
  Real.sqrt n * scoreMean n (fun i => M.x k (U i t) * M.delta U F n i t)

/-- The fitted scores can share training observations. These are conditions
on the realized scores, without an independence assumption on their errors. -/
structure Approx (P : Measure Ω) (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) : Prop where
  meas : ∀ n i, Measurable (F n i)
  first : ∀ k, TendstoInMeasure P (M.shift U F k) atTop 0
  second : smallSquare P (fun i => M.score ∘ U i) F

end Model

end
end CausalEconometrics.BLP
