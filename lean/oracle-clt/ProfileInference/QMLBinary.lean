import ProfileInference.QMLTweedie

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

namespace Binary

/-- The latent impact is equally likely to be +1 or −1. The signal adds
independent standard Gaussian noise. Risk integrates over the signal. -/
def term (m : ℝ) (g : ℝ → ℝ) (x : ℝ) := gaussianPDFReal m 1 x * (g x - m)^2
def loss (g : ℝ → ℝ) (x : ℝ) := (term 1 g x + term (-1) g x)/2
def risk (g : ℝ → ℝ) := ∫ x, loss g x

def affine (a b x : ℝ) := a*x + b
def oracle (x : ℝ) :=
  (gaussianPDFReal 1 1 x - gaussianPDFReal (-1) 1 x) /
    (gaussianPDFReal 1 1 x + gaussianPDFReal (-1) 1 x)

theorem second (m : ℝ) :
    (∫ x, x^2 ∂gaussianReal m 1) = 1 + m^2 := by
  have h : MemLp (fun x => x) 2 (gaussianReal m 1) :=
    IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have e := variance_eq_sub h
  rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at e
  norm_num at e
  linarith

theorem termInt (m a b : ℝ) : Integrable (term m (affine a b)) := by
  have h : MemLp (fun x => x) 2 (gaussianReal m 1) :=
    IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have hi : Integrable (fun x => (a*x+b-m)^2) (gaussianReal m 1) :=
    (((h.const_mul a).add (memLp_const b)).sub (memLp_const m)).integrable_sq
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hi
  simp only [toReal_gaussianPDF,smul_eq_mul] at hi
  exact hi

theorem termMean (m a b : ℝ) :
    (∫ x, term m (affine a b) x) = a^2 + (a*m+b-m)^2 := by
  have h : MemLp (fun x => x) 2 (gaussianReal m 1) :=
    IsGaussian.hasGaussianLaw_id.memLp (by simp)
  have h₁ := (h.integrable_sq).const_mul (a^2)
  have h₂ := (h.integrable (by norm_num)).const_mul (2*a*(b-m))
  unfold term affine
  simp_rw [← smul_eq_mul]
  rw [← integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  simp_rw [show ∀ x : ℝ, (a*x+b-m)^2 = a^2*x^2 + 2*a*(b-m)*x + (b-m)^2
    from fun x => by ring]
  rw [integral_add (f := fun x => a^2*x^2+2*a*(b-m)*x) (h₁.add h₂) (integrable_const _),
      integral_add h₁ h₂,
      integral_const_mul,integral_const_mul,second,integral_id_gaussianReal]
  simp
  ring

theorem affineInt (a b : ℝ) : Integrable (loss (affine a b)) :=
  ((termInt 1 a b).add (termInt (-1) a b)).div_const 2

theorem affineRisk (a b : ℝ) :
    risk (affine a b) = 1/2 + 2*(a-1/2)^2 + b^2 := by
  unfold risk loss
  rw [integral_div,integral_add (termInt 1 a b) (termInt (-1) a b),termMean,termMean]
  ring

end Binary

end
end CausalEconometrics.EventQML
