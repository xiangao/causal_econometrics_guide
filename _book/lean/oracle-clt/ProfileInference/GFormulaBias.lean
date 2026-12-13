import ProfileInference.GFormulaLogit
import ProfileInference.GFormulaProjection

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.GFormula
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (X A V R : Ω → ℝ)

/-- The first projection residual R=A-f(X) has at least the mean
Bernoulli variance. Conditional averaging of the later treatment and
independence of V give its covariance with R as E[R change]. -/
theorem belowOne (unit : (∫ ω, X ω^2 ∂P) = 1)
    (ha : ∀ᵐ ω ∂P, A ω = 0 ∨ A ω = 1)
    (ix : Integrable (fun ω => X ω^2) P) (ir : Integrable (fun ω => R ω^2) P)
    (ic : Integrable (fun ω => R ω*change (X ω) (A ω) (V ω)) P)
    (ip : Integrable (fun ω => treat (X ω)*(1-treat (X ω))) P)
    (floor : (∫ ω, treat (X ω)*(1-treat (X ω)) ∂P) ≤ ∫ ω, R ω^2 ∂P) :
    0 < (∫ ω, R ω^2 ∂P) ∧
    (∫ ω, R ω*change (X ω) (A ω) (V ω) ∂P) / (∫ ω, R ω^2 ∂P) < 1 := by
  have low := integral_mono
    ((integrable_const (μ := P) (21/100:ℝ)).sub ((ix.const_mul 2).div_const 25))
    ip (fun ω => noise (X ω))
  have up := integral_mono_ae (ic.const_mul 2)
    (ir.add ((ix.add (integrable_const _)).div_const 50))
    (ha.mono fun ω h => comparison (X ω) (A ω) (V ω) (R ω) h)
  simp only [Pi.sub_apply,Pi.add_apply] at low up
  rw [integral_sub (integrable_const _) ((ix.const_mul 2).div_const 25),
      integral_const,integral_div,integral_const_mul,unit] at low
  erw [integral_const_mul,integral_add ir ((ix.add (integrable_const (1:ℝ))).div_const 50),
    integral_div,integral_add ix (integrable_const _),unit,integral_const] at up
  simp at low up
  have p : 0 < ∫ ω, R ω^2 ∂P := by linarith
  exact ⟨p,(div_lt_iff₀ p).mpr (by linarith)⟩

omit [IsProbabilityMeasure P] in
theorem selectionPositive (mass : 0 < P (Function.support V))
    (int : Integrable (fun ω => selection (X ω) (A ω) (V ω)) P) :
    0 < ∫ ω, selection (X ω) (A ω) (V ω) ∂P := by
  apply (integral_pos_iff_support_of_nonneg_ae _ int).mpr
  · exact mass.trans_le (measure_mono fun ω h => (selectedShock _ _ _ h).ne')
  · filter_upwards with ω
    by_cases h : V ω = 0
    · simp [selection,h]
    exact (selectedShock _ _ _ h).le

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : Submodule ℝ E) [U.HasOrthogonalProjection]
  (D B L Y : E) [(U ⊔ ℝ ∙ D : Submodule ℝ E).HasOrthogonalProjection]

theorem biased {x y : ℝ} (ha : early U D ≠ 0) (hb : late U D B ≠ 0)
    (full : normal U D B (Y-(1/2:ℝ) • L) (1/2) (1/2))
    (short : normal U D B Y x y) (firstStage : first U D L = 1)
    (small : response U D B < 1) (sel : 0 < ⟪late U D B,L⟫) :
    1/2 < y ∧ 3/2 < x+y := by
  have k : 0 < confounding U D B L := div_pos sel (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hb))
  obtain ⟨hy,_,e⟩ := omitted U D B L Y ha hb full short
  rw [firstStage] at e
  constructor
  · linarith
  linarith [mul_pos k (sub_pos.mpr small)]

end
end CausalEconometrics.GFormula
