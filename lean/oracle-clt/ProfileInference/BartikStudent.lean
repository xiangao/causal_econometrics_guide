import ProfileInference.BartikControls
import ProfileInference.KernelInterval

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]

/-- Regress the shocks on their controls and the candidate loading.
The variance estimate drops the tested direction. -/
def pass (V : Space K) (w g : Vec K) (q : ℝ) :=
  |⟪w,g⟫| ≤ q * (‖w‖ * scale (augment V w) g)

def accepts (U : Space L) (s : K → Vec L) (V : Space K) (y x : Vec L)
    (g : Vec K) (q t : ℝ) := pass V (loading U s (y - t • x)) g q

variable (V : Space K) {w m : Vec K} {σ : ℝ}

theorem outside (hw : w ∈ Vᗮ) (ne : w ≠ 0) : w ∉ V := by
  intro h
  exact ne (inner_self_eq_zero.mp ((V.mem_orthogonal _).mp hw _ h))

theorem shifted (hw : w ∈ Vᗮ) (hm : m ∈ V) (hs : 0 < σ) (q : ℝ) (z : Vec K) :
    pass V w (m + σ • z) q ↔ pass V w z q := by
  rw [pass,pass,inner_add_right,(V.mem_orthogonal' _).mp hw _ hm,zero_add,
    real_inner_smul_right,abs_mul,abs_of_pos hs,
    scaleSignal _ (within V w hm) hs,mul_left_comm ‖w‖ σ,mul_left_comm q σ,
    mul_le_mul_iff_right₀ hs]

theorem calibration (hw : w ∈ Vᗮ) (ne : w ≠ 0) (hm : m ∈ V) (hs : 0 < σ)
    (n : finrank ℝ V + 1 < Fintype.card K) (q : ℝ) :
    stdGaussian (Vec K) {z | pass V w (m + σ • z) q} =
    student (Fintype.card K - finrank ℝ V - 1) (central q) := by
  have d := kernelDF V w (outside V hw ne)
  have pos : 0 < df (augment V w) := by omega
  have hc : MeasurableSet (central q) := measurableSet_le (by fun_prop) measurable_const
  rw [← d,← (studentLaw _ _ (extra V w) ne).measure_preimage hc.nullMeasurableSet]
  apply measure_congr
  filter_upwards [scalePositive _ _ (extra V w) ne pos] with z hz
  have p := mul_pos (norm_pos_iff.mpr ne) hz
  simp only [Set.mem_ofPred_eq,Set.mem_preimage,central,abs_div,abs_of_pos p,div_le_iff₀ p]
  exact shifted V hw hm hs q z

/-- There is no assumption on the first stage. The treatment and nuisance
coefficients may be arbitrary functions of the shock vector. -/
theorem coverage (U : Space L) (s : K → Vec L) (link : Linked U s V)
    (u : Vec L) (ne : loading U s u ≠ 0) (hm : m ∈ V) (hs : 0 < σ)
    (n : finrank ℝ V + 1 < Fintype.card K)
    (x c : Vec K → Vec L) (ctrl : ∀ g, c g ∈ U) (β q : ℝ) :
    stdGaussian (Vec K) {z |
      let g := m + σ • z
      accepts U s V (c g + β • x g + u) (x g) g q β} =
    student (Fintype.card K - finrank ℝ V - 1) (central q) := by
  have e (g : Vec K) : loading U s (c g + β • x g + u - β • x g) = loading U s u := by
    rw [adjusted,structural U s _ _ (ctrl g),add_sub_cancel_left]
  simp only [accepts,e]
  exact calibration V ((linkedIff U s V).mp link u) ne hm hs n q

end
end CausalEconometrics.Bartik
