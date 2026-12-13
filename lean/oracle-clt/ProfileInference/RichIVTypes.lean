import ProfileInference.RichIVCompliers

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

def typeWeight (D : Trial Ω) (p q : Ω → ℝ) (ω : Ω) :=
  (p ω-q ω)*bit (D.W false ω) + p ω*(1-q ω)*(bit (D.W true ω)-bit (D.W false ω))

omit m₀ in
theorem always (D : Trial Ω) (p q : Ω → ℝ) (ω : Ω)
    (a : D.W false ω = true) (b : D.W true ω = true) :
    typeWeight D p q ω = p ω-q ω := by simp [typeWeight,a,b,bit]

omit m₀ in
theorem complier (D : Trial Ω) (p q : Ω → ℝ) (ω : Ω) (c : ω ∈ D.C) :
    typeWeight D p q ω = p ω*(1-q ω) := by simp [typeWeight,c.1,c.2,bit]

omit m₀ in
theorem never (D : Trial Ω) (p q : Ω → ℝ) (ω : Ω)
    (a : D.W false ω = false) (b : D.W true ω = false) :
    typeWeight D p q ω = 0 := by simp [typeWeight,a,b,bit]

namespace Model
variable {D : Trial Ω} (h : Model m D P p)
include h

theorem signed (q : Ω → ℝ) (mq : Measurable[m] q) (iq : MemLp q 2 P)
    {Y g : Ω → ℝ} {r : Bool → Ω → ℝ} (y : Response P m D.Z D.C Y g r)
    (b : Ω → ℝ) (e : ∀ z ω, r z ω = b ω + bit (D.W z ω) * g ω) :
    moment P (residual D.Z q) Y =
      ∫ ω, (p ω-q ω)*b ω + typeWeight D p q ω * g ω ∂P := by
  let f := fun z ω => (bit z-q ω)*r z ω
  have mix := h.assignment.mixture f (fun z => (measurable_const.sub mq).mul (y.meas z))
    (fun z => ((memLp_const (bit z)).sub iq).integrable_mul (y.square z))
  rw [moment,y.observed]
  refine mix.trans (integral_congr_ae ?_)
  filter_upwards with ω
  simp only [f,e,typeWeight,show bit true = 1 from rfl,show bit false = 0 from rfl]
  ring

theorem signedRatio (q : Ω → ℝ) (mq : Measurable[m] q) (iq : MemLp q 2 P) :
    ratio P (residual D.Z q) D.received D.outcome =
      (∫ ω, (p ω-q ω)*D.Y false ω + typeWeight D p q ω * D.gain ω ∂P) /
      ∫ ω, typeWeight D p q ω ∂P := by
  have y := h.signed q mq iq h.outcome (D.Y false) (by
    intro z ω
    cases he : D.W z ω <;> simp [Trial.response,Trial.gain,he,bit])
  have w := h.signed q mq iq h.treatment (fun _ => 0) (by simp)
  simp only [mul_zero,zero_add,mul_one] at w
  rw [ratio,y,w]

end Model

namespace Diagnostic
open scoped Matrix

def covariate : Fin 5 → ℝ := ![-2,-1,0,1,2]
def prob : Fin 5 → ℝ := ![9/16,4/16,14/16,4/16,9/16]
def base : Fin 5 → ℝ := ![1,0,1,0,1]

theorem overlap (i : Fin 5) : 0 < prob i ∧ prob i < 1 := by
  fin_cases i <;> norm_num [prob]

/-- Equal probability on five points. No population signal in either
additional RESET regressor, though the propensity is not constant. -/
theorem noSignal (j : Fin 4) :
    (∑ i, (prob i - 1/2) * covariate i ^ j.val) = 0 := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ,prob,covariate]

/-- Full compliance and zero individual effects. The outcome is base
under both assignments. The common mass 1/5 cancels. -/
theorem falseSlope :
    (∑ i, (prob i - 1/2)*base i) / (∑ i, prob i*(1-1/2)) = 2/5 := by
  norm_num [Fin.sum_univ_succ,prob,base]

end Diagnostic

end
end CausalEconometrics.RichIV
