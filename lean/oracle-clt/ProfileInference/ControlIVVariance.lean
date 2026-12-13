import ProfileInference.ControlIVRows

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.ControlIV
noncomputable section
open scoped RealInnerProductSpace
open CausalEconometrics.Dose Module
variable {ι : Type} [Fintype ι]

namespace Design
variable (D : Design ι)

theorem manualGap (y : Vec ι) :
    ‖y - D.stage.starProjection y‖^2 =
    ‖D.fullᗮ.starProjection y‖^2 + (D.beta y + D.rho y)^2 * ‖D.v‖^2 := by
  have e : y - D.stage.starProjection y =
      D.fullᗮ.starProjection y + (D.beta y + D.rho y) • D.v := by
    rw [Submodule.starProjection_orthogonal_val,full,
      extend _ D.vPerp D.nv,rho,add_sub_cancel]
    abel
  rw [e,norm_add_sq_real,(D.full.mem_orthogonal' _).mp (D.fullᗮ.starProjection_apply_mem y)
    _ (D.full.smul_mem _ D.vmem),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_zero,add_zero]

theorem sse (w y : Vec ι) (hw : center D.i w = D.h + D.v) (N : ℝ) :
    ‖D.structuralResidual y‖^2 / N = cross D.i y y N -
      2 * D.beta y * cross D.i w y N + D.beta y ^ 2 * cross D.i w w N := by
  have e : D.structuralResidual y = center D.i y - D.beta y • center D.i w := by
    rw [hw,structuralResidual,center,sub_sub]
  rw [e,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm (center D.i w) (center D.i y),crossSelf _ _ _ D.ni,
    centeredCross D.i w y N D.ni,crossSelf _ _ _ D.ni]
  ring

end Design

variable {S Ω : Type} (X : ℕ → Ω → S) (z w y : S → ℝ)

def structMS (n : ℕ) (ω : Ω) := sample X y y n ω -
  2 * iv X z w y n ω * sample X w y n ω + iv X z w y n ω ^ 2 * sample X w w n ω

def augMS (n : ℕ) (ω : Ω) := structMS X z w y n ω - control X z w y n ω ^ 2 *
  (sample X w w n ω - sample X z w n ω ^ 2 / sample X z z n ω)

theorem fittedMS (n : ℕ) (ω : Ω) (D : Design (Fin n)) (hn : 0 < n)
    (hi : D.i = ones n) (hh : D.h = fittedW (ones n) (col X n ω z) (col X n ω w))
    (hv : D.v = residual (ones n) (col X n ω z) (col X n ω w))
    (hb : D.beta (col X n ω y) = iv X z w y n ω)
    (hr : D.rho (col X n ω y) = control X z w y n ω) :
    structMS X z w y n ω = ‖D.structuralResidual (col X n ω y)‖^2 / n ∧
    augMS X z w y n ω = ‖D.fullᗮ.starProjection (col X n ω y)‖^2 / n := by
  have hw : center D.i (col X n ω w) = D.h + D.v := by
    rw [hi,hh,hv,residual]; abel
  have e := D.sse _ (col X n ω y) hw n
  rw [hi,hb,rows,rows,rows] at e
  have zz : center (ones n) (col X n ω z) ≠ 0 := by
    intro h
    apply D.nh
    rw [hh,fittedW,h,smul_zero]
  have r := residualSize (ones n) (col X n ω z) (col X n ω w) n (by rw [← hi]; exact D.ni)
    zz (by positivity)
  rw [← hv,rows,rows,rows] at r
  have eq : structMS X z w y n ω = ‖D.structuralResidual (col X n ω y)‖^2 / n := e.symm
  refine ⟨eq,?_⟩
  rw [augMS,eq,D.residualGap,hr,← r]
  ring

end
end CausalEconometrics.ControlIV
