import ProfileInference.BartikExample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]

variable (U : Space L) (s : K → Vec L) (a u : Vec L)
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → Vec K} {v : K → ℝ}
  (e : Cutoff.Experiment P (fun ω k => g ω k) (fun _ => 0) v)

theorem addOrth (a b : Vec L) : orth U (a + b) = orth U a + orth U b := by
  rw [orth,orth,orth,map_add]; abel

theorem dotOrth (a : Vec L) : ⟪orth U a,a⟫ = ‖orth U a‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rhs; rw [orth]
  rw [inner_sub_right,(U.mem_orthogonal' _).mp (orthMem U a) _
    (U.starProjection_apply_mem _),sub_zero]

theorem olsExpand (g : Vec K) :
    ‖orth U (instrument s g + a)‖^2 =
      ‖orth U (instrument s g)‖^2 + 2 * score U s g a + ‖orth U a‖^2 := by
  rw [addOrth,norm_add_sq_real,score]
  have e (z : Vec L) : ⟪orth U z,orth U a⟫ = ⟪orth U z,a⟫ := by
    conv_lhs => rhs; rw [orth]
    rw [inner_sub_right,(U.mem_orthogonal' _).mp (orthMem U z) _
      (U.starProjection_apply_mem _),sub_zero]
  rw [e]

include e

theorem olsNum :
    (∫ ω, ⟪orth U (instrument s (g ω) + a),u⟫ ∂P) = ⟪orth U a,u⟫ := by
  simp_rw [addOrth,inner_add_left]
  change (∫ ω, score U s (g ω) u + _ ∂P) = _
  rw [integral_add ((shockL2 U s e u).integrable (by norm_num)) (integrable_const _),
    zero U s e,integral_const,probReal_univ,one_smul,zero_add]

theorem olsDen :
    (∫ ω, ‖orth U (instrument s (g ω) + a)‖^2 ∂P) =
    strength U s v + ‖orth U a‖^2 := by
  have i : Integrable (fun ω => ‖orth U (instrument s (g ω))‖^2) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq,coordinate]
    exact integrable_finsetSum _ (fun l _ => (e.l2 (row U s l)).integrable_sq)
  have t := ((shockL2 U s e a).integrable (by norm_num)).const_mul (2:ℝ)
  have j : Integrable (fun ω => ‖orth U (instrument s (g ω))‖^2 +
      2 * score U s (g ω) a) P := i.add t
  simp_rw [olsExpand]
  rw [integral_add j (integrable_const _),integral_add i t,energy U s e,
    integral_const_mul,zero U s e,integral_const,probReal_univ,one_smul,mul_zero,add_zero]

theorem olsRoot (β b : ℝ) (rel : 0 < strength U s v + ‖orth U a‖^2) :
    (∫ ω, (β-b) * ‖orth U (instrument s (g ω) + a)‖^2 +
      ⟪orth U (instrument s (g ω) + a),u⟫ ∂P) = 0 ↔
    b = β + ⟪orth U a,u⟫ / (strength U s v + ‖orth U a‖^2) := by
  have i : Integrable (fun ω => ‖orth U (instrument s (g ω) + a)‖^2) P :=
    Integrable.of_integral_ne_zero ((olsDen U s a e).symm ▸ rel.ne')
  have t : Integrable (fun ω => ⟪orth U (instrument s (g ω) + a),u⟫) P := by
    simp_rw [addOrth,inner_add_left]
    exact ((shockL2 U s e u).integrable (by norm_num)).add (integrable_const _)
  rw [integral_add (i.const_mul _) t,integral_const_mul,olsDen U s a e,olsNum U s a u e,
    ← sub_eq_iff_eq_add',eq_div_iff rel.ne']
  constructor <;> intro h <;> linarith

end
end CausalEconometrics.Bartik
