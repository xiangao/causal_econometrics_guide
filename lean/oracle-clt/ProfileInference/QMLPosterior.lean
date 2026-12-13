import ProfileInference.QMLGaussian
import Mathlib.Probability.ConditionalExpectation

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {P : Measure Ω} {Y : Ω → I → ℝ} {L : Ω → ℝ}

def fittedMean (m : ℝ) (μ a y : I → ℝ) := m + linear a (y-μ)

theorem meanLinear (hy : ∀ i, MemLp (fun ω => Y ω i) 2 P) [IsProbabilityMeasure P]
    (a : I → ℝ) :
    (∫ ω, linear a (Y ω) ∂P) = linear a (fun i => ∫ ω, Y ω i ∂P) := by
  unfold linear
  rw [integral_finsetSum _ fun i _ => ((hy i).integrable (by norm_num)).const_mul (a i)]
  simp [integral_const_mul]

/-- The covariance solve gives the exact conditional expectation at known
Gaussian parameters, including a nonzero prior mean. -/
theorem conditionalMean (h : HasGaussianLaw (fun ω => (L ω,Y ω)) P)
    (ml : Measurable L) (my : Measurable Y) {a : I → ℝ}
    (ha : NormalEquation P L Y a) :
    P[L | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω => fittedMean (∫ z, L z ∂P) (fun i => ∫ z, Y z i ∂P) a (Y ω) := by
  have := h.isProbabilityMeasure
  let f := fun ω => linear a (Y ω)
  have hy : ∀ i, MemLp (fun ω => Y ω i) 2 P :=
    fun i => (h.snd.map_fun (ContinuousLinearMap.proj i)).memLp (by simp)
  have il : Integrable L P := h.fst.integrable
  have iy : Integrable f P := (linearL2 hy a).integrable (by norm_num)
  have mf : Measurable f := by unfold f linear; fun_prop
  have sf : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] f := by
    have m := comap_measurable (m := inferInstance) Y
    exact (show Measurable (fun y => linear a y) by unfold linear; fun_prop).comp m
      |>.stronglyMeasurable
  have e := condExp_indep_eq (μ := P) (ml.sub mf).comap_le my.comap_le
    (comap_measurable (L - f)).stronglyMeasurable (independentError h ha)
  have c := condExp_sub il iy (MeasurableSpace.comap Y inferInstance)
  rw [condExp_of_stronglyMeasurable my.comap_le sf iy] at c
  filter_upwards [c.symm.trans e] with ω hω
  simp only [Pi.sub_apply,integral_sub il iy] at hω
  unfold f at hω
  rw [meanLinear hy] at hω
  simp only [fittedMean,linear,Pi.sub_apply,mul_sub,sum_sub_distrib] at hω ⊢
  linarith

end
end CausalEconometrics.EventQML
