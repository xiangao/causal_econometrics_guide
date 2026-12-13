import ProfileInference.QMLPosterior
import ProfileInference.QMLSample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

open scoped Matrix

variable {I : Type} [Fintype I]

/-- Lz = y−μ, Lᵀu = z. The packages solve in this order for each unit. -/
theorem twoSolves (L : Matrix I I ℝ) (r z u : I → ℝ)
    (hz : L *ᵥ z = r) (hu : Lᵀ *ᵥ u = z) :
    (L * Lᵀ) *ᵥ u = r ∧ r ⬝ᵥ u = ∑ i, z i ^ 2 := by
  constructor
  · rw [← Matrix.mulVec_mulVec,hu,hz]
  · rw [dotProduct_comm,← hz,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hu]
    simp [dotProduct,sq]

theorem logDet [LinearOrder I] (L : Matrix I I ℝ) (hl : L.IsLowerTriangular)
    (hp : ∀ i, 0 < L i i) :
    Real.log (L * Lᵀ).det = ∑ i, Real.log ((L i i)^2) := by
  rw [Matrix.det_mul,Matrix.det_transpose,L.det_of_isLowerTriangular hl,← sq,
    ← prod_pow,Real.log_prod (fun i _ => pow_ne_zero 2 (hp i).ne')]

theorem choleskyScore [LinearOrder I] (L : Matrix I I ℝ)
    (hl : L.IsLowerTriangular) (hp : ∀ i, 0 < L i i)
    (r z u : I → ℝ) (hz : L *ᵥ z = r) (hu : Lᵀ *ᵥ u = z) :
    Real.log (L * Lᵀ).det + r ⬝ᵥ u =
      ∑ i, score 1 ((L i i)^2) ((L i i * z i)^2) := by
  rw [logDet L hl hp,(twoSolves L r z u hz hu).2,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [score,one_mul,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 (hp i).ne')]

/-- The code solves against the observed residual rather than the latent
cross-covariance. The two contractions agree. -/
theorem swapSolve (C : Matrix I I ℝ) (a b r u : I → ℝ)
    (ha : a ᵥ* C = b) (hu : C *ᵥ u = r) :
    linear b u = linear a r := by
  change b ⬝ᵥ u = a ⬝ᵥ r
  rw [← hu,Matrix.dotProduct_mulVec,ha]

theorem posteriorSolve {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → I → ℝ} {L : Ω → ℝ} (h : HasGaussianLaw (fun ω => (L ω,Y ω)) P)
    (ml : Measurable L) (my : Measurable Y) {a : I → ℝ}
    (ha : NormalEquation P L Y a) (u : Ω → I → ℝ)
    (hu : ∀ ω, (Matrix.of fun i j => cov[fun z => Y z i,fun z => Y z j; P]) *ᵥ u ω =
      Y ω - fun i => ∫ z, Y z i ∂P) :
    P[L | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun ω =>
      (∫ z, L z ∂P) + linear (fun i => cov[L,fun z => Y z i; P]) (u ω) := by
  filter_upwards [conditionalMean h ml my ha] with ω hω
  rw [hω,fittedMean]
  congr 1
  exact (swapSolve _ a _ _ _ (funext fun j => (ha j).symm) (hu ω)).symm

end
end CausalEconometrics.EventQML
