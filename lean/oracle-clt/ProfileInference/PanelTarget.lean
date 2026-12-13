import ProfileInference.PanelLocal
import ProfileInference.PanelBias

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

variable (i : Time) (b : BLP.OOB.Column ℝ)

def effect (r : ℝ) := 1/2+r
def outcomeMean (r : ℝ) := 3/2*r

theorem effectAt :
    (∫ z, b.x (dev i z.2)*tau z i ∂profiles) =
      ∫ u, b.x (dev i u)*effect (dev i u) ∂shocks := by
  have e (z : Profile) : tau z i = effect (dev i z.2)+hidden z := by
    unfold tau covariate effect dev hidden
    ring
  have h := testInt b i hiddenInt
  have a : Integrable (fun u => effect (dev i u)) shocks :=
    (integrable_const _).add (devInt i)
  have zero : (∫ z, b.x (dev i z.2)*hidden z ∂profiles) = 0 := by
    apply oddZero
    intro z
    rw [devFlip,hiddenFlip,mul_neg]
  simp_rw [e,mul_add]
  erw [integral_add (testInt b i (a.comp_snd firms)) h,zero,add_zero,
    integral_fun_snd (fun u => b.x (dev i u)*effect (dev i u))]
  simp

theorem effectMean : (∫ z, tau z i ∂profiles) = 1/2 := by
  have h := effectAt i ⟨fun _ => 1,measurable_const,fun _ => by simp⟩
  simp only [one_mul,effect] at h
  rw [h,integral_add (integrable_const _) (devInt i),devMean]
  simp

theorem attenuation (r : ℝ) : slope r - effect r = -r/4 := by
  unfold slope effect
  ring

theorem propMean : (∫ f, propensity f ∂firms) = 1/2 := by
  have eq := (normalNeg.prod normalNeg).integral_comp
    (normalNegEmbedding.prodMap normalNegEmbedding) propensity
  change (∫ f, propensity (-f.1,-f.2) ∂firms) = ∫ f, propensity f ∂firms at eq
  simp_rw [propFlip] at eq
  rw [integral_sub (integrable_const _) (probInt normal)] at eq
  simp only [integral_const,probReal_univ,one_smul] at eq
  linarith

theorem outcomeAt :
    (∫ z, b.x (dev i z.2)*((1+propensity z.1)*dev i z.2) ∂profiles) =
      ∫ u, b.x (dev i u)*outcomeMean (dev i u) ∂shocks := by
  have e (z : Profile) : b.x (dev i z.2)*((1+propensity z.1)*dev i z.2) =
      (1+propensity z.1)*(b.x (dev i z.2)*dev i z.2) := by ring
  have q (u) : b.x (dev i u)*outcomeMean (dev i u) = 3/2*(b.x (dev i u)*dev i u) := by
    rw [outcomeMean]; ring
  simp_rw [e,q]
  rw [integral_prod_mul (fun f => 1+propensity f) (fun u => b.x (dev i u)*dev i u),
    integral_add (integrable_const _) (probInt normal),propMean,integral_const_mul]
  norm_num

/-- The excess loss of using the conditional treatment effect as the
local regression slope, per unit of residual treatment variance. -/
theorem lossGap (r : ℝ) : (effect r - slope r)^2 = r^2/16 := by
  unfold effect slope
  ring

end
end CausalEconometrics.Panel
