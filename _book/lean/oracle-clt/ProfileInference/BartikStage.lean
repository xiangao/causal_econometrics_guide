import ProfileInference.BartikPopulation
import ProfileInference.CutoffSampling

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]

variable (U : Space L) (s : K → Vec L)

/-- The observed treatment can respond to the same shocks. -/
def treatment (π : ℝ) (v : Vec L) (g : Vec K) := π • instrument s g + v

theorem stage (π : ℝ) (v : Vec L) (g : Vec K) :
    score U s g (treatment s π v g) =
    π * ‖orth U (instrument s g)‖^2 + score U s g v := by
  have eq (z : Vec L) : ⟪orth U z,z⟫ = ‖orth U z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs =>
      rhs
      rw [orth]
    rw [inner_sub_right,(U.mem_orthogonal' _).mp (orthMem U z) _ (U.starProjection_apply_mem z),
      sub_zero]
  rw [score,treatment,inner_add_right,real_inner_smul_right,eq]; rfl

def row (l : L) (k : K) := orth U (s k) l

theorem coordinate (g : Vec K) (l : L) :
    orth U (instrument s g) l = Cutoff.eval (row U s l) g := by
  have e : orth U (instrument s g) = ∑ k, g k • orth U (s k) := by
    simp only [orth,instrument,map_sum,map_smul,smul_sub,sum_sub_distrib]
  rw [e]
  simp [Cutoff.eval,row,mul_comm]

def strength (v : K → ℝ) := ∑ k, ‖orth U (s k)‖^2 * v k

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → Vec K} {v : K → ℝ}
  (e : Cutoff.Experiment P (fun ω k => g ω k) (fun _ => 0) v)
include e

theorem energy :
    (∫ ω, ‖orth U (instrument s (g ω))‖^2 ∂P) = strength U s v := by
  simp_rw [EuclideanSpace.real_norm_sq_eq,coordinate]
  rw [integral_finsetSum _ (fun l _ => (e.l2 (row U s l)).integrable_sq)]
  have a (l : L) : (∫ ω, Cutoff.eval (row U s l) (g ω)^2 ∂P) =
      Cutoff.spread (row U s l) v := by
    simpa [Cutoff.eval] using e.secondMoment (row U s l)
  simp_rw [a]
  unfold Cutoff.spread row strength
  rw [sum_comm]
  simp_rw [EuclideanSpace.real_norm_sq_eq,sum_mul]

omit [IsProbabilityMeasure P] in
theorem shockL2 (u : Vec L) : MemLp (fun ω => score U s (g ω) u) 2 P := by
  have eq (ω : Ω) : score U s (g ω) u = Cutoff.eval (loading U s u) (g ω) := by
    rw [collapse,PiLp.inner_apply,Cutoff.eval]
    exact sum_congr rfl fun _ _ => by rw [Real.inner_apply,mul_comm]
  simp_rw [eq]
  exact e.l2 _

theorem zero (u : Vec L) : (∫ ω, score U s (g ω) u ∂P) = 0 := by
  rw [shockMoment U s u (m := 0) (fun k => (e.square k).integrable (by norm_num)) e.mean]
  simp [collapse]

theorem expectedStage (π : ℝ) (a : Vec L) :
    (∫ ω, score U s (g ω) (treatment s π a (g ω)) ∂P) = π * strength U s v := by
  have i : Integrable (fun ω => ‖orth U (instrument s (g ω))‖^2) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq,coordinate]
    exact integrable_finsetSum _ (fun l _ => (e.l2 (row U s l)).integrable_sq)
  simp_rw [stage]
  rw [integral_add (i.const_mul π) ((shockL2 U s e a).integrable (by norm_num)),
    integral_const_mul,energy U s e,zero U s e,add_zero]

end
end CausalEconometrics.Bartik
