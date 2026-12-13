import ProfileInference.PanelMoment

import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

abbrev Time := Fin 5
abbrev Shocks := EuclideanSpace ℝ Time
abbrev Firm := ℝ × ℝ
abbrev Profile := Firm × Shocks
abbrev normal := gaussianReal 0 1
abbrev firms := normal.prod normal
abbrev shocks := stdGaussian Shocks
abbrev profiles := firms.prod shocks

/-- Reflect only the common component of the five measurement errors. -/
def reflectMean (u : Shocks) : Shocks :=
  WithLp.toLp 2 (fun i => u i - 2*bar u.ofLp)

theorem meanFlip (u : Shocks) : bar (reflectMean u).ofLp = -bar u.ofLp := by
  simp [reflectMean,bar,Fin.sum_univ_succ]
  ring

theorem twice (u : Shocks) : reflectMean (reflectMean u) = u := by
  ext i
  change reflectMean u i - 2*bar (reflectMean u).ofLp = u i
  rw [meanFlip]
  change u i - 2*bar u.ofLp - 2*(-bar u.ofLp) = _
  ring

theorem sameNorm (u : Shocks) : ‖reflectMean u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  simp [reflectMean,bar,Fin.sum_univ_succ]
  ring

def orthogonal : Shocks ≃ₗᵢ[ℝ] Shocks where
  toFun := reflectMean
  invFun := reflectMean
  left_inv := twice
  right_inv := twice
  map_add' u v := by
    ext i
    simp [reflectMean,bar,Finset.sum_add_distrib]
    ring
  map_smul' a u := by
    ext i
    simp [reflectMean,bar,← Finset.mul_sum]
    ring
  norm_map' := sameNorm

theorem normalNeg : MeasurePreserving (fun x : ℝ => -x) normal normal :=
  ⟨by fun_prop,by rw [gaussianReal_map_neg,neg_zero]⟩

theorem normalNegEmbedding : MeasurableEmbedding (fun x : ℝ => -x) :=
  (MeasurableEquiv.neg ℝ).measurableEmbedding

theorem preserved : MeasurePreserving reflectMean shocks shocks :=
  ⟨orthogonal.continuous.measurable,stdGaussian_map orthogonal⟩

theorem embedding : MeasurableEmbedding reflectMean :=
  orthogonal.toHomeomorph.toMeasurableEquiv.measurableEmbedding

def flip := Prod.map (Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x)) reflectMean

theorem oddZero (g : Profile → ℝ) (h : ∀ z, g (flip z) = -g z) :
    ∫ z, g z ∂profiles = 0 := by
  have e : (∫ z, g (flip z) ∂profiles) = ∫ z, g z ∂profiles :=
    ((normalNeg.prod normalNeg).prod preserved).integral_comp
      ((normalNegEmbedding.prodMap normalNegEmbedding).prodMap embedding) g
  simp_rw [h,integral_neg] at e
  linarith

end
end CausalEconometrics.Panel
