import ProfileInference.KernelResidual
import ProfileInference.BartikStage

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → Vec K} {v : K → ℝ} (U : Space L) (s : K → Vec L)

theorem relevance (hv : ∀ k, 0 ≤ v k) {k : K} (pos : 0 < v k) (varies : s k ∉ U) :
    0 < strength U s v := by
  have nn : orth U (s k) ≠ 0 := by
    rw [orth,← Submodule.starProjection_orthogonal_val]
    exact mt (residualZero U _).mp varies
  exact sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (hv i))
    ⟨k,mem_univ _,mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr nn)) pos⟩

def reduced (s : K → Vec L) (π β : ℝ) (a c u : Vec L) (g : Vec K) :=
  c + β • treatment s π a g + u

variable (e : Cutoff.Experiment P (fun ω k => g ω k) (fun _ => 0) v)
include e

theorem stageInt (π : ℝ) (a : Vec L) :
    Integrable (fun ω => score U s (g ω) (treatment s π a (g ω))) P := by
  simp_rw [stage]
  have i : Integrable (fun ω => ‖orth U (instrument s (g ω))‖^2) P := by
    simp_rw [EuclideanSpace.real_norm_sq_eq,coordinate]
    exact integrable_finsetSum _ (fun l _ => (e.l2 (row U s l)).integrable_sq)
  exact (i.const_mul π).add ((shockL2 U s e a).integrable (by norm_num))

/-- In Equations 5 and 7 the treatment and structural errors are fixed
under shock reassignment. Their regional correlation is unrestricted. -/
theorem identifies {π : ℝ} (first : π ≠ 0) (rel : 0 < strength U s v)
    (β : ℝ) (a u : Vec L) {c : Vec L} (hc : c ∈ U) (b : ℝ) :
    (∫ ω, score U s (g ω) (reduced s π β a c u (g ω)) -
       b*score U s (g ω) (treatment s π a (g ω)) ∂P) = 0 ↔ b = β := by
  refine identify (E := fun ω => score U s (g ω) u)
    (fun ω => error U s _ _ _ hc β) (stageInt U s e π a)
    ((shockL2 U s e u).integrable (by norm_num)) (zero U s e u) ?_ b
  rw [expectedStage U s e]
  exact mul_ne_zero first rel.ne'

omit [IsProbabilityMeasure P] in
theorem variance (u : Vec L) :
    Var[fun ω => score U s (g ω) u; P] = Cutoff.spread (loading U s u) v := by
  have eq (ω : Ω) : score U s (g ω) u = Cutoff.eval (loading U s u) (g ω) := by
    rw [collapse,PiLp.inner_apply,Cutoff.eval]
    exact sum_congr rfl fun _ _ => by rw [Real.inner_apply,mul_comm]
  simp_rw [eq]
  exact e.samplingVariance _

theorem tail (u : Vec L) {b : ℝ} (hb : 0 < b) :
    P.real {ω | b ≤ |score U s (g ω) u|} ≤ Cutoff.spread (loading U s u) v / b^2 := by
  have h := meas_ge_le_variance_div_sq (shockL2 U s e u) hb
  rw [zero U s e] at h
  simp only [sub_zero] at h
  rw [measureReal_def,← variance U s e u]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]

/-- Slope accuracy separates score concentration and first-stage failure. -/
theorem precision (x : Ω → Vec L) (u : Vec L) {c : Vec L} (hc : c ∈ U)
    (β : ℝ) {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    P.real {ω | ε ≤ |score U s (g ω) (c + β • x ω + u) / score U s (g ω) (x ω) - β|} ≤
    P.real {ω | |score U s (g ω) (x ω)| < d} + Cutoff.spread (loading U s u) v / (ε*d)^2 := by
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (tail U s e u (mul_pos he hd))))
  intro ω h
  by_cases bad : |score U s (g ω) (x ω)| < d
  · exact Or.inl bad
  have p := hd.trans_le (le_of_not_gt bad)
  rw [Set.mem_ofPred,discrepancy U s _ _ _ hc β (abs_pos.mp p),abs_div,le_div_iff₀ p] at h
  exact Or.inr ((mul_le_mul_of_nonneg_left (le_of_not_gt bad) he.le).trans h)

end
end CausalEconometrics.Bartik
