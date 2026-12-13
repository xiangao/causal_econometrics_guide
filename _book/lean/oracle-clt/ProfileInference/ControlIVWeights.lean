import ProfileInference.ControlIVFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

def dual (x : Vec ι) := (‖x‖^2)⁻¹ • x

theorem dualApply (x y : Vec ι) : ⟪dual x,y⟫ = slope x y := by
  rw [dual,real_inner_smul_left,slope,div_eq_inv_mul]

theorem dualNorm (x : Vec ι) (hx : x ≠ 0) : ‖dual x‖^2 = 1/‖x‖^2 := by
  rw [dual,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have n := norm_ne_zero_iff.mpr hx
  field_simp

namespace Design
variable (D : Design ι)
def contrast := dual D.v - dual D.h

theorem applyRho (y : Vec ι) : ⟪D.contrast,y⟫ = D.rho y := by
  rw [contrast,inner_sub_left,dualApply,dualApply]; rfl

theorem contrastInside : D.contrast ∈ D.full :=
  D.full.sub_mem (D.full.smul_mem _ D.vmem) (D.full.smul_mem _ D.hmem)

theorem contrastNorm : ‖D.contrast‖^2 = 1/‖D.v‖^2 + 1/‖D.h‖^2 := by
  have o : ⟪dual D.v,dual D.h⟫ = 0 := by
    rw [real_inner_comm,dual,dual,real_inner_smul_left,real_inner_smul_right,D.hv]
    ring
  rw [contrast,norm_sub_sq_real,o,dualNorm _ D.nv,dualNorm _ D.nh]
  ring

theorem contrastNe : D.contrast ≠ 0 := by
  have a := norm_pos_iff.mpr D.nh
  have b := norm_pos_iff.mpr D.nv
  have p : 0 < ‖D.contrast‖^2 := by rw [D.contrastNorm]; positivity
  exact fun h => by simp [h] at p

def signal (a b r : ℝ) := a • D.i + b • D.h + (b + r) • D.v

theorem signalMem (a b r : ℝ) : D.signal a b r ∈ D.full :=
  D.full.add_mem (D.full.add_mem (D.full.smul_mem _ D.imem)
    (D.full.smul_mem _ D.hmem)) (D.full.smul_mem _ D.vmem)

theorem recover (a b r : ℝ) :
    D.beta (D.signal a b r) = b ∧ D.rho (D.signal a b r) = r := by
  have bh : D.beta (D.signal a b r) = b := by
    rw [beta,slope,signal,inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right,← real_inner_comm D.h D.i,D.ih,D.hv,
      real_inner_self_eq_norm_sq,mul_zero,mul_zero,zero_add,add_zero,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr D.nh))]
  refine ⟨bh,?_⟩
  rw [rho,bh,slope,signal,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,← real_inner_comm D.v D.i,
    ← real_inner_comm D.v D.h,D.iv,D.hv,real_inner_self_eq_norm_sq,
    mul_zero,mul_zero,zero_add,zero_add,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr D.nv))]
  ring

/-- If the population first-stage slope is π and the fitted slope is p,
the true centered disturbance is v + (1-π/p)h. -/
def conditionalMean (a b r k : ℝ) :=
  a • D.i + b • (D.h + D.v) + r • (D.v + (1-k) • D.h)

theorem conditionalShift (a b r k : ℝ) :
    D.conditionalMean a b r k = D.signal a (b + r*(1-k)) (r*k) := by
  unfold conditionalMean signal
  module

theorem generatedBias (a b r k : ℝ) :
    D.beta (D.conditionalMean a b r k) - b = r*(1-k) ∧
    D.rho (D.conditionalMean a b r k) = r*k := by
  rw [D.conditionalShift]
  obtain ⟨e,f⟩ := D.recover a (b + r*(1-k)) (r*k)
  exact ⟨by rw [e]; ring,f⟩

end Design

end
end CausalEconometrics.ControlIV
