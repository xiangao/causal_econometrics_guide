import ProfileInference.CutoffCorrection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

variable {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : Ω → ι → ℝ} {m v : ι → ℝ}

/-- Conditional on the score design and fixed bandwidths. -/
structure Experiment (P : Measure Ω) (Y : Ω → ι → ℝ) (m v : ι → ℝ) : Prop where
  square : ∀ i, MemLp (fun ω => Y ω i) 2 P
  mean : ∀ i, (∫ ω, Y ω i ∂P) = m i
  variance : ∀ i, Var[fun ω => Y ω i; P] = v i
  independent : ∀ i j, i ≠ j → IndepFun (fun ω => Y ω i) (fun ω => Y ω j) P

def spread (a v : ι → ℝ) := ∑ i, a i ^ 2 * v i

namespace Experiment
variable (e : Experiment P Y m v) (a : ι → ℝ)
include e

omit [IsProbabilityMeasure P] in
theorem l2 : MemLp (fun ω => eval a (Y ω)) 2 P :=
  memLp_finsetSum univ (fun i _ => (e.square i).const_mul (a i))

theorem expectation : (∫ ω, eval a (Y ω) ∂P) = eval a m := by
  unfold eval
  rw [integral_finsetSum _ (fun i _ => ((e.square i).integrable (by norm_num)).const_mul _)]
  simp_rw [integral_const_mul,e.mean]

omit [IsProbabilityMeasure P] in
theorem samplingVariance : Var[fun ω => eval a (Y ω); P] = spread a v := by
  let f : ι → Ω → ℝ := fun i ω => a i * Y ω i
  have eq : (fun ω => eval a (Y ω)) = ∑ i, f i := by
    funext ω
    simp [eval,f]
  rw [eq,IndepFun.variance_sum (fun i _ => (e.square i).const_mul (a i))]
  · unfold spread
    simp_rw [variance_const_mul,e.variance]
  · intro i _ j _ ne
    exact (e.independent i j ne).comp (show Measurable (fun x : ℝ => a i*x) by fun_prop)
      (show Measurable (fun x : ℝ => a j*x) by fun_prop)

theorem secondMoment :
    (∫ ω, eval a (Y ω)^2 ∂P) = spread a v + (eval a m)^2 := by
  have h := e.samplingVariance a
  rw [variance_eq_sub (e.l2 a),e.expectation] at h
  exact sub_eq_iff_eq_add.mp h

theorem mse (θ : ℝ) :
    (∫ ω, (eval a (Y ω) - θ)^2 ∂P) = spread a v + (eval a m - θ)^2 := by
  have i := (e.l2 a).integrable (by norm_num)
  have t : MemLp (fun ω => eval a (Y ω) - θ) 2 P := (e.l2 a).sub (memLp_const _)
  have h := variance_eq_sub t
  rw [variance_sub_const,integral_sub i (integrable_const _),e.expectation,
    integral_const,probReal_univ,one_smul,e.samplingVariance] at h
  exact sub_eq_iff_eq_add.mp h.symm
  exact i.aestronglyMeasurable

end Experiment

end
end CausalEconometrics.Cutoff
