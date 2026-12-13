import ProfileInference.ControlIVWeights

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

namespace Design
variable (D : Design ι)
def seRho (y : Vec ι) := ‖D.contrast‖ * scale D.full y
def seBeta (y : Vec ι) := ‖dual D.h‖ * scale D.full y

theorem positiveSE (n : 3 < Fintype.card ι) (a b r : ℝ) {σ : ℝ} (hs : 0 < σ) :
    ∀ᵐ e ∂stdGaussian (Vec ι), 0 < D.seRho (D.signal a b r + σ • e) := by
  have dfp : 0 < df D.full := by rw [D.degrees]; omega
  filter_upwards [scalePositive D.full _ D.contrastInside D.contrastNe dfp] with e he
  rw [seRho,scaleSignal _ (D.signalMem a b r) hs]
  exact mul_pos (norm_pos_iff.mpr D.contrastNe) (mul_pos hs he)

theorem centeredLaw (a b r : ℝ) {σ : ℝ} (hs : 0 < σ) :
    MeasurePreserving (fun e => (D.rho (D.signal a b r + σ • e) - r) /
      D.seRho (D.signal a b r + σ • e)) (stdGaussian (Vec ι))
      (student (Fintype.card ι - 3)) := by
  have eq : (fun e => (D.rho (D.signal a b r + σ • e) - r) /
      D.seRho (D.signal a b r + σ • e)) =
      fun e => ⟪D.contrast,e⟫ / (‖D.contrast‖ * scale D.full e) := by
    funext e
    rw [← D.applyRho,inner_add_right,D.applyRho,(D.recover a b r).2,
      real_inner_smul_right,add_sub_cancel_left,seRho,scaleSignal _ (D.signalMem a b r) hs,
      mul_left_comm _ σ,mul_div_mul_left _ _ hs.ne']
  rw [eq,← D.degrees]
  exact studentLaw _ _ D.contrastInside D.contrastNe

/-- Under the null, the generated column causes no shift, whatever the
realized first stage. Each fixed full-rank design has the same law. -/
theorem dwh (a b k : ℝ) {σ : ℝ} (hs : 0 < σ) (n : 3 < Fintype.card ι) (q : ℝ) :
    stdGaussian (Vec ι) {e |
      let y := D.conditionalMean a b 0 k + σ • e
      |D.rho y| ≤ q * D.seRho y} = student (Fintype.card ι - 3) (central q) := by
  have hc : MeasurableSet (central q) := measurableSet_le (by fun_prop) measurable_const
  rw [← (D.centeredLaw a b 0 hs).measure_preimage hc.nullMeasurableSet]
  apply measure_congr
  filter_upwards [D.positiveSE n a b 0 hs] with e he
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,central,D.conditionalShift,
    zero_mul,add_zero,sub_zero,abs_div,abs_of_pos he,div_le_iff₀ he]

def structuralResidual (y : Vec ι) :=
  y - (slope D.i y • D.i + D.beta y • (D.h + D.v))

theorem residualGap (y : Vec ι) :
    ‖D.structuralResidual y‖^2 =
    ‖D.fullᗮ.starProjection y‖^2 + (D.rho y)^2 * ‖D.v‖^2 := by
  have e : D.structuralResidual y = D.fullᗮ.starProjection y + D.rho y • D.v := by
    rw [structuralResidual,Submodule.starProjection_orthogonal_val,full,
      extend _ D.vPerp D.nv,D.stageFit,rho,sub_smul,smul_add]
    abel
  rw [e,norm_add_sq_real,(D.full.mem_orthogonal' _).mp (D.fullᗮ.starProjection_apply_mem y)
    _ (D.full.smul_mem _ D.vmem),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_zero,add_zero]

theorem naiveVariance (y : Vec ι) :
    D.seBeta y ^ 2 = ‖D.fullᗮ.starProjection y‖^2 / (df D.full : ℝ) / ‖D.h‖^2 := by
  rw [seBeta,mul_pow,dualNorm _ D.nh,scale,div_pow,Real.sq_sqrt (by positivity)]
  ring

end Design

end
end CausalEconometrics.ControlIV
