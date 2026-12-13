import OracleCLT

open MeasureTheory ProbabilityTheory
namespace CausalEconometrics.BART
noncomputable section

/-- Sufficient statistics from the partial residuals and inverse
observation variances, with the variance of the normal leaf prior. -/
structure Leaf where
  v : ℝ
  b : ℝ
  M : ℝ
  pos : 0 < v
  nonneg : 0 ≤ b

namespace Leaf
variable (L : Leaf)

def k := 1 + L.b*L.v
def precision := 1/L.v + L.b
def mean := L.M / L.precision
def variance := 1/L.precision
def logFactor := -(Real.log L.k)/2 + L.M^2*L.v/(2*L.k)
def factor := Real.exp L.logFactor

theorem kPos : 0 < L.k := by
  have := L.pos; have := L.nonneg; unfold k; positivity

theorem precisionPos : 0 < L.precision :=
  add_pos_of_pos_of_nonneg (one_div_pos.mpr L.pos) L.nonneg

theorem varPos : 0 < L.variance := one_div_pos.mpr L.precisionPos

theorem factorPos : 0 < L.factor := Real.exp_pos _

theorem multiply : L.precision * L.v = L.k := by
  have := L.pos
  unfold k precision
  field_simp

theorem varianceForm : L.variance = L.v / L.k := by
  have := L.pos; have := L.precisionPos
  rw [variance,← L.multiply]
  field_simp

theorem meanForm (h : 0 < L.b) :
    L.b * (L.M / L.b) / L.precision = L.mean := by
  rw [mul_div_cancel₀ _ h.ne',mean]

def likelihood (x : ℝ) := Real.exp (L.M*x - L.b*x^2/2)

/-- Completing the square before restoring the density constants. -/
theorem completeSquare (x : ℝ) :
    -x^2/(2*L.v) + (L.M*x - L.b*x^2/2) =
    L.M^2*L.v/(2*L.k) + -(x-L.mean)^2/(2*L.variance) := by
  have hv := L.pos
  have hp := L.precisionPos
  rw [← L.multiply,mean,variance]
  have e : L.b = L.precision - 1/L.v := by unfold precision; ring
  rw [e]
  field_simp
  ring

theorem factorForm : L.factor = (Real.sqrt L.k)⁻¹ *
    Real.exp (L.M^2*L.v/(2*L.k)) := by
  rw [factor,logFactor,Real.exp_add,neg_div,Real.exp_neg,Real.exp_half,Real.exp_log L.kPos]

end Leaf

variable {I : Type*}

def stats (v : ℝ) (hv : 0 < v) (w r : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset I) : Leaf :=
  ⟨v,∑ i ∈ s, w i,∑ i ∈ s, w i*r i,hv,Finset.sum_nonneg (fun i _ => hw i)⟩

/-- Relative likelihood versus the same observations with a zero
leaf mean. Observation-specific normalizing constants cancel. -/
theorem leafLikelihood (v : ℝ) (hv : 0 < v) (w r : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset I) (x : ℝ) :
    (stats v hv w r hw s).likelihood x =
      ∏ i ∈ s, Real.exp (-(w i)*(r i-x)^2/2) / Real.exp (-(w i)*(r i)^2/2) := by
  simp_rw [← Real.exp_sub]
  rw [← Real.exp_sum,Leaf.likelihood]
  congr 1
  simp only [stats,Finset.sum_mul,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end CausalEconometrics.BART
