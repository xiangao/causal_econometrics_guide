import ProfileInference.QMLFour

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

namespace Four

/-- Take P to be the conditional law at a given impact type. -/
theorem signalLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → Row} (h : HasGaussianLaw Z P) (b : ℝ)
    (hm : ∀ i, (∫ ω, Z ω i ∂P) = b * loading i)
    (hc : ∀ i j, cov[fun ω => Z ω i,fun ω => Z ω j; P] = V i j) :
    P.map (fun ω => linear weight (Z ω)) = gaussianReal b 1 := by
  have := h.isProbabilityMeasure
  have hf : HasGaussianLaw (fun ω => linear weight (Z ω)) P := by
    simpa only [gainApply] using h.map_fun (gain weight)
  have hi : ∀ i, MemLp (fun ω => Z ω i) 2 P :=
    fun i => (h.map_fun (ContinuousLinearMap.proj i)).memLp (by simp)
  have mean : (∫ ω, linear weight (Z ω) ∂P) = b := by
    rw [meanLinear hi]
    simp_rw [hm]
    norm_num [linear,weight,loading,Fin.sum_univ_succ]
    ring
  have varianceOne : Var[fun ω => linear weight (Z ω); P] = 1 := by
    rw [← covariance_self hf.aemeasurable]
    unfold linear
    rw [covariance_fun_sum_fun_sum (fun i => (hi i).const_mul (weight i))
      (fun i => (hi i).const_mul (weight i))]
    simp only [covariance_const_mul_left,covariance_const_mul_right,hc,← mul_assoc]
    refine Eq.trans ?_ unitNoise
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (weight j) (weight i)]
  rw [hf.map_eq_gaussianReal,mean,varianceOne]
  simp

/-- The two precision quadratics share a common offset. Their normalized
likelihood contrast therefore depends on one statistic. -/
def kernel (v : ℝ) := Real.exp (-v/2)

theorem normalized (x c : ℝ) :
    (kernel (c + (x-1)^2) - kernel (c + (x-(-1))^2)) /
    (kernel (c + (x-1)^2) + kernel (c + (x-(-1))^2)) = Binary.oracle x := by
  have h (b : ℝ) : kernel (c + (x-b)^2) =
      Real.exp (-c/2) * Real.exp (-(x-b)^2/2) := by
    rw [kernel,← Real.exp_add]; congr 1; ring
  have hp : 0 < Real.sqrt (2 * Real.pi * ↑(1 : NNReal)) := by positivity
  rw [h,h,← mul_sub,← mul_add,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  unfold Binary.oracle gaussianPDFReal
  rw [← mul_sub,← mul_add,mul_div_mul_left _ _ (inv_ne_zero hp.ne')]
  norm_num

end Four

end
end CausalEconometrics.EventQML
