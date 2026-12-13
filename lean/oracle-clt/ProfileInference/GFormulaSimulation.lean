import ProfileInference.CutoffSampling
import ProfileInference.GFormulaSubstitution

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

open Cutoff
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Index all nB draws from each regime by I. The argument c is the
outcome coefficient of the intermediate variable times its fitted SD. -/
def weight (c : ℝ) (i : Bool × I) :=
  (if i.1 then c else -c) / (Fintype.card I : ℝ)

def error (c : ℝ) (x : Bool × I → ℝ) := eval (weight c) x

theorem paired (c : ℝ) (x : Bool × I → ℝ) :
    error c x = c * ((∑ i, x (true,i)) - ∑ i, x (false,i)) / (Fintype.card I : ℝ) := by
  simp [error,eval,weight,Fintype.sum_prod_type,← mul_sum]
  ring

theorem reuse (c : ℝ) (x : Bool × I → ℝ) (same : ∀ i, x (true,i) = x (false,i)) :
    error c x = 0 := by simp [paired,same]

theorem coefficient (a b d l σ : ℝ) (x : Bool × I → ℝ) (n : 0 < Fintype.card I) :
    (∑ i, (a+b+d*(l+σ*x (true,i))-d*(σ*x (false,i)))) / (Fintype.card I : ℝ)
    = a+b+d*l + error (d*σ) x := by
  have p : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [mul_add,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum,paired]
  field_simp
  ring

variable (c : ℝ) {Z : Ω → Bool × I → ℝ}
  (e : Experiment P Z (fun _ => 0) (fun _ => 1))
include e

theorem unbiased : (∫ ω, error c (Z ω) ∂P) = 0 := by
  simpa [eval,error] using e.expectation (weight c)

theorem monteCarlo (n : 0 < Fintype.card I) :
    (∫ ω, error c (Z ω)^2 ∂P) = 2*c^2/(Fintype.card I : ℝ) := by
  have p : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [show (fun ω => error c (Z ω)^2) = (fun ω => eval (weight c) (Z ω)^2) by rfl,
    e.secondMoment]
  simp [eval,spread,weight,Fintype.sum_prod_type]
  field_simp
  ring

theorem tail (n : 0 < Fintype.card I) {r : ℝ} (hr : 0 < r) :
    P {ω | r ≤ |error c (Z ω)|} ≤ ENNReal.ofReal (2*c^2/(Fintype.card I : ℝ)/r^2) := by
  have h := meas_ge_le_variance_div_sq (e.l2 (weight c)) hr
  have t : (∫ ω, eval (weight c) (Z ω) ∂P) = 0 := unbiased c e
  rw [variance_eq_sub (e.l2 (weight c)),t] at h
  simpa [← show error (I := I) c = eval (weight c) from rfl,monteCarlo c e n] using h

end
end CausalEconometrics.GFormula
