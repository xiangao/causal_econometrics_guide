import ProfileInference.BLPInterval

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

/-- Binary-treatment branch of grf::get_scores.causal_forest. Here m
estimates the overall conditional mean and a estimates the CATE. -/
def forestScore (d y q m a : ℝ) := a + (d-q)/(q*(1-q))*(y-(m+a*(d-q)))

theorem forestAIPW (d y q m a : ℝ) (binary : d = 0 ∨ d = 1) (hq : 0 < q) (uq : q < 1) :
    forestScore d y q m a =
      IRM.augmented d y q (m-q*a) (m+(1-q)*a) := by
  have p := sub_pos.mpr uq
  unfold forestScore IRM.augmented
  rcases binary with rfl|rfl <;> field_simp <;> ring

theorem trueScore (d p y₀ τ ε : ℝ) :
    forestScore d (y₀+d*τ+ε) p (y₀+p*τ) τ = τ + (d-p)/(p*(1-p))*ε := by
  unfold forestScore
  ring

theorem noiseVariance (p : ℝ) (lo : 0 < p) (hi : p < 1) :
    p*((1-p)/(p*(1-p)))^2 + (1-p)*((0-p)/(p*(1-p)))^2 =
      1/p+1/(1-p) := by
  have pos := sub_pos.mpr hi
  field_simp
  ring

namespace Example

/-- Gram matrix of 1 and five independent uniform covariates. -/
def G : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun j k =>
  if j = 0 then (if k = 0 then 1 else 1/2)
  else if k = 0 then 1/2 else if j = k then 1/3 else 1/4

def B : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun j k =>
  if j = 0 then (if k = 0 then 16 else -6)
  else if k = 0 then -6 else if j = k then 12 else 0

set_option maxHeartbeats 1200000 in
theorem product : B * G = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_succ,B,G,Matrix.one_apply]

theorem fullRank : G.det ≠ 0 := by
  have e := congrArg Matrix.det product
  rw [Matrix.det_mul,Matrix.det_one] at e
  exact right_ne_zero_of_mul (e ▸ one_ne_zero)

theorem inverse : G⁻¹ = B := by
  calc
    G⁻¹ = (B * G) * G⁻¹ := by rw [product,one_mul]
    _ = B := by rw [mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr fullRank),mul_one]

def beta (j : Fin 6) : ℝ := if j = 0 then 1 else if j = 1 then 2 else 0

omit [MeasurableSpace Z] in
theorem effect (x : Fin 6 → Z → ℝ) (one : ∀ z, x 0 z = 1) (z : Z) :
    predict x beta z = 1+2*x 1 z := by
  norm_num [predict,beta,Fin.sum_univ_succ,one]
  ring

end Example

end
end CausalEconometrics.BLP
