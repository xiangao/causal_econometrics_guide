import ProfileInference.LMTPVariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

abbrev Record := History × ℝ
abbrev population := histories.prod normal

def early (z : Record) := middle z.1
def late (z : Record) := loading z.1 * z.2
def oracle (z : Record) := early z + 0.3 * late z

@[fun_prop]
theorem oracleMeas : Measurable oracle := by
  unfold oracle early late
  fun_prop

theorem earlyLp : MemLp early 2 population := by
  rw [memLp_two_iff_integrable_sq (f := early) ((middleMeas.comp measurable_fst).aestronglyMeasurable)]
  exact middleLp.integrable_sq.comp_fst _

theorem lateLp : MemLp late 2 population := by
  rw [memLp_two_iff_integrable_sq (by unfold late; fun_prop)]
  simp only [late,mul_pow]
  exact loadingLp.integrable_sq.mul_prod
    (IsGaussian.memLp_two_id (μ := normal)).integrable_sq

theorem oracleLp : MemLp oracle 2 population :=
  earlyLp.add (lateLp.const_mul _)

theorem oracleMean : ∫ z, oracle z ∂population = 0 := by
  unfold oracle
  rw [integral_add (earlyLp.integrable (by norm_num))
    ((lateLp.integrable (by norm_num)).const_mul _),integral_const_mul]
  unfold early late
  rw [integral_fun_fst middle,middleMean,integral_prod_mul loading (fun e => e),
    integral_id_gaussianReal]
  simp

theorem uncorrelated : ∫ z, early z * late z ∂population = 0 := by
  simp only [early,late,← mul_assoc]
  rw [integral_prod_mul (fun h => middle h * loading h) (fun e => e),
    integral_id_gaussianReal,mul_zero]

def benchmark := 1 + 0.09 * 2 * (invMean true + invMean false)

theorem oracleVariance : Var[oracle; population] = benchmark := by
  rw [variance_eq_integral oracleMeas.aemeasurable,oracleMean]
  have h (z : Record) : (oracle z - 0)^2 =
      early z^2 + 0.6 * (early z * late z) + 0.09 * late z^2 := by
    unfold oracle
    ring
  have h₁ : Integrable (fun z => 0.6 * (early z * late z)) population :=
    (earlyLp.integrable_mul lateLp).const_mul _
  have h₂ : (∫ z, early z^2 ∂population) = 1 := by
    unfold early
    rw [integral_fun_fst (fun h => middle h^2),middleSquare]
    simp
  have h₃ : (∫ z, late z^2 ∂population) = 2*(invMean true + invMean false) := by
    simp only [late,mul_pow]
    rw [integral_prod_mul (fun h => loading h^2) (fun e : ℝ => e^2),normalSquare,
      loadingSquare,mul_one]
  simp_rw [h]
  erw [integral_add (earlyLp.integrable_sq.add h₁) (lateLp.integrable_sq.const_mul 0.09),
    integral_add earlyLp.integrable_sq h₁,integral_const_mul,integral_const_mul,
    uncorrelated,h₂,h₃,benchmark]
  ring

theorem variancePositive : 0 < benchmark := by
  have h (a : Bool) : 0 ≤ invMean a := by
    rw [← meanInverse]
    exact integral_nonneg fun x => inv_nonneg.mpr (followPos a x).le
  unfold benchmark
  have := h true
  have := h false
  positivity

end
end CausalEconometrics.LMTP
