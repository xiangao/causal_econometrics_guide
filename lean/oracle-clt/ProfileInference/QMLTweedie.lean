import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

open scoped NNReal

theorem densityDerivative (m x : ℝ) (v : ℝ≥0) :
    HasDerivAt (gaussianPDFReal m v) ((m-x)*gaussianPDFReal m v x / v) x := by
  have h := (((((hasDerivAt_id' x).sub_const m).pow 2).neg.div_const
    (2*(v : ℝ))).exp).const_mul (Real.sqrt (2 * Real.pi * v))⁻¹
  rw [gaussianPDFReal_def]
  convert h using 1
  simp only [Pi.neg_apply,Pi.pow_apply]
  push_cast
  ring

variable {I : Type} [Fintype I]

def marginal (p a : I → ℝ) (v : ℝ≥0) (x : ℝ) :=
  ∑ i, p i * gaussianPDFReal (a i) v x

def numerator (p a : I → ℝ) (v : ℝ≥0) (x : ℝ) :=
  ∑ i, a i * (p i * gaussianPDFReal (a i) v x)

theorem marginalDerivative (p a : I → ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (marginal p a v) ((numerator p a v x - x*marginal p a v x)/v) x := by
  have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
    (densityDerivative (a i) x v).const_mul (p i)
  convert h using 1 <;> try rfl
  simp only [numerator,marginal,mul_sum,← sum_sub_distrib,sum_div]
  exact sum_congr rfl fun i _ => by ring

/-- Tweedie's identity for an arbitrary finite prior and additive Gaussian noise. -/
theorem tweedie (p a : I → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ)
    (hp : 0 < marginal p a v x) :
    x + v * deriv (fun y => Real.log (marginal p a v y)) x =
      numerator p a v x / marginal p a v x := by
  rw [((marginalDerivative p a v x).log hp.ne').deriv]
  have hn : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp
  ring

/-- The Gaussian marginal score gives the affine update. -/
theorem normalScore (m x : ℝ) (s v : ℝ≥0) (h : s + v ≠ 0) :
    x + v * deriv (fun y => Real.log (gaussianPDFReal m (s+v) y)) x =
      m + s / ((s : ℝ) + v) * (x-m) := by
  have hp := gaussianPDFReal_pos m (s+v) x h
  rw [((densityDerivative m x (s+v)).log hp.ne').deriv]
  have hn : (↑(s+v) : ℝ) ≠ 0 := by exact_mod_cast h
  rw [← NNReal.coe_add]
  field_simp
  push_cast
  ring

end
end CausalEconometrics.EventQML
