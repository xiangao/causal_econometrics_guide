import ProfileInference.LTMLEGaussian

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

/-- The inverse joint probability includes a cross term since both
decisions depend on the baseline. -/
def lastMoment (a : Bool) :=
  1 + moment (c a) (s a) 0 + moment (k a) (s a/2) (s a) +
    moment (c a+k a) (3*s a/2) (s a)

theorem jointInt (a : Bool) : Integrable (fun x => (joint a x)⁻¹) covariates := by
  simp_rw [expand]
  exact (((integrable_const _).add (waveInt _ _ _)).add (waveInt _ _ _)).add (waveInt _ _ _)

theorem jointMean (a : Bool) : ∫ x, (joint a x)⁻¹ ∂covariates = lastMoment a := by
  simp_rw [expand]
  have sum (f g h : Covariates → ℝ) (i : Integrable f covariates)
      (j : Integrable g covariates) (l : Integrable h covariates) :
      (∫ x, 1 + f x + g x + h x ∂covariates) =
        1 + (∫ x, f x ∂covariates) + (∫ x, g x ∂covariates) + ∫ x, h x ∂covariates := by
    have ij : Integrable (fun x => 1 + f x) covariates := (integrable_const _).add i
    have ijk : Integrable (fun x => 1 + f x + g x) covariates := ij.add j
    rw [integral_add ijk l,integral_add ij j,integral_add (integrable_const _) i]
    simp
  rw [sum _ _ _ (waveInt _ _ _) (waveInt _ _ _) (waveInt _ _ _)]
  simp only [waveMean,lastMoment]

def firstMoment (a : Bool) := 1 + moment (c a) (s a) 0

theorem actionInt (a : Bool) : Integrable (fun x => (action a x)⁻¹) normal := by
  simp_rw [inverse,exp_add]
  exact (integrable_const _).add ((integrable_exp_mul_gaussianReal _).const_mul _)

theorem actionMean (a : Bool) : ∫ x, (action a x)⁻¹ ∂normal = firstMoment a := by
  have g : (∫ z, exp (s a*z) ∂normal) = exp ((s a)^2/2) := by
    simpa [mgf,normal] using mgf_gaussianReal (HasLaw.id (μ := normal)) (s a)
  simp_rw [inverse,exp_add]
  rw [integral_add (integrable_const _) ((integrable_exp_mul_gaussianReal _).const_mul _),
    integral_const_mul,g,← exp_add]
  simp [firstMoment,moment]

def shock (a : Bool) (x : Covariates) := (action a x.1)⁻¹ * x.2^2

theorem shockInt (a : Bool) : Integrable (shock a) covariates :=
  (actionInt a).mul_prod (IsGaussian.memLp_two_id (μ := normal)).integrable_sq

theorem shockMean (a : Bool) : ∫ x, shock a x ∂covariates = firstMoment a := by
  unfold shock
  rw [integral_prod_mul (fun x => (action a x)⁻¹) (fun v => v^2),actionMean,
    LMTP.normalSquare,mul_one]

end
end CausalEconometrics.LTMLE
