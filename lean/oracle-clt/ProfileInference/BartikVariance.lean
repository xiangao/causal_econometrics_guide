import ProfileInference.BartikExample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Bartik
noncomputable section

open Dose RichIV Module
variable {L K : Type} [Fintype L] [Fintype K]

def meat (w g : Vec K) := ∑ k, w k ^ 2 * (g k ^ 2)

theorem clusterCell {m : K → ℝ} {s : K → Vec L} (U : Space L)
    (mass : supported s m) (y : Vec L) (g : Vec K) (k : K) :
    m k * g k * cell U s m y k = g k * loading U s y k := by
  change m k * g k * (loading U s y k / m k) = _
  by_cases h : m k = 0
  · simp [h,loading,(mass k).2 h]
  field_simp

theorem hc0 {m : K → ℝ} {s : K → Vec L} (U : Space L)
    (mass : supported s m) (y : Vec L) (g : Vec K) :
    ∑ k, (m k * g k * cell U s m y k)^2 = meat (loading U s y) g := by
  simp_rw [clusterCell U mass,mul_pow]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem plugIn (w a g : Vec K) (d : ℝ) :
    meat (w-d • a) g = meat w g -
      2*d*(∑ k, w k * a k * g k^2) + d^2 * meat a g := by
  simp only [meat,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,mul_sum,
    ← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → Vec K} {v : K → ℝ}
  (e : Cutoff.Experiment P (fun ω k => g ω k) (fun _ => 0) v)
include e

theorem unbiased (w : Vec K) :
    (∫ ω, meat w (g ω) ∂P) = Cutoff.spread w v := by
  unfold meat Cutoff.spread
  rw [integral_finsetSum _ (fun k _ => (e.square k).integrable_sq.const_mul _)]
  refine sum_congr rfl fun k _ => ?_
  have h := e.variance k
  rw [variance_eq_sub (e.square k),e.mean,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] at h
  rw [integral_const_mul]
  exact congrArg (w k ^ 2 * ·) h

omit [IsProbabilityMeasure P] in
theorem uncertainty (w : Vec K) (fourth : ∀ k, MemLp (fun ω => g ω k ^ 2) 2 P) :
    Var[fun ω => meat w (g ω); P] = ∑ k, w k ^ 4 * Var[fun ω => g ω k ^ 2; P] := by
  let t := fun k ω => w k ^ 2 * (g ω k ^ 2)
  rw [show (fun ω => meat w (g ω)) = ∑ k, t k from by funext ω; simp [t,meat]]
  rw [IndepFun.variance_sum (fun k _ => (fourth k).const_mul (w k ^ 2))]
  · refine sum_congr rfl fun k _ => ?_
    rw [variance_const_mul]
    ring
  · intro i _ j _ hij
    exact (e.independent i j hij).comp
      (show Measurable (fun x : ℝ => w i ^ 2 * x^2) by fun_prop)
      (show Measurable (fun x : ℝ => w j ^ 2 * x^2) by fun_prop)

theorem nullVariance (U : Space L) (s : K → Vec L) (a u : Vec L) {c : Vec L}
    (hc : c ∈ U) (π β : ℝ) :
    (∫ ω, meat (loading U s (reduced s π β a c u (g ω) -
      β • treatment s π a (g ω))) (g ω) ∂P) =
    Var[fun ω => score U s (g ω) u; P] := by
  simp only [reduced,adjusted,structural U s _ _ hc,add_sub_cancel_left]
  rw [unbiased e,variance U s e]

end
end CausalEconometrics.Bartik
