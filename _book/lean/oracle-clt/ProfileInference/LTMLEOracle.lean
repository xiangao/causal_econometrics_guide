import ProfileInference.LTMLEVariance

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

abbrev Record := History × ℝ
abbrev population := histories.prod normal

def delayed (z : Record) := loading z.1 * z.2
def oracle (z : Record) := (1/2)*early z.1 + delayed z

@[fun_prop]
theorem oracleMeas : Measurable oracle := by unfold oracle delayed; fun_prop

theorem baselineLp : MemLp (fun z : Record => early z.1) 2 population := by
  rw [memLp_two_iff_integrable_sq (f := fun z : Record => early z.1) (earlyMeas.comp measurable_fst).aestronglyMeasurable]
  exact earlyLp.integrable_sq.comp_fst _

theorem delayedLp : MemLp delayed 2 population := by
  rw [memLp_two_iff_integrable_sq (by unfold delayed; fun_prop)]
  simp only [delayed,mul_pow]
  exact loadingLp.integrable_sq.mul_prod (IsGaussian.memLp_two_id (μ := normal)).integrable_sq

theorem oracleLp : MemLp oracle 2 population := (baselineLp.const_mul _).add delayedLp

theorem oracleMean : ∫ z, oracle z ∂population = 0 := by
  have d : (∫ z, delayed z ∂population) = 0 := by
    unfold delayed
    rw [integral_prod_mul loading (fun e => e),integral_id_gaussianReal,mul_zero]
  unfold oracle
  rw [integral_add ((baselineLp.integrable (by norm_num)).const_mul (1/2:ℝ))
    (delayedLp.integrable (by norm_num)), integral_const_mul,
    integral_fun_fst early,earlyMean,d]
  simp

theorem cross : ∫ z, early z.1 * delayed z ∂population = 0 := by
  simp only [delayed,← mul_assoc]
  rw [integral_prod_mul (fun h => early h * loading h) (fun e => e),
    integral_id_gaussianReal,mul_zero]

def benchmark := (firstMoment true + firstMoment false)/4 + lastMoment true + lastMoment false

theorem oracleVariance : Var[oracle; population] = benchmark := by
  rw [variance_eq_integral oracleMeas.aemeasurable,oracleMean]
  have h (z : Record) : (oracle z - 0)^2 =
      (1/4)*early z.1^2 + early z.1 * delayed z + delayed z^2 := by
    unfold oracle
    ring
  have i : Integrable (fun z : Record => (1/4)*early z.1^2 + early z.1 * delayed z) population :=
    (baselineLp.integrable_sq.const_mul _).add (baselineLp.integrable_mul delayedLp)
  have l : (∫ z, delayed z^2 ∂population) = lastMoment true + lastMoment false := by
    simp only [delayed,mul_pow]
    rw [integral_prod_mul (fun h => loading h^2) (fun e : ℝ => e^2),
      LMTP.normalSquare,loadingSquare,mul_one]
  have j : Integrable (fun z => early z.1 * delayed z) population := baselineLp.integrable_mul delayedLp
  simp_rw [h]
  rw [integral_add i delayedLp.integrable_sq,integral_add (baselineLp.integrable_sq.const_mul _)
    j,integral_const_mul,integral_fun_fst (fun h => early h^2),
    earlySquare,cross,l,benchmark]
  simp
  ring

theorem positive : 0 < benchmark := by
  unfold benchmark firstMoment lastMoment moment
  positivity

end
end CausalEconometrics.LTMLE
