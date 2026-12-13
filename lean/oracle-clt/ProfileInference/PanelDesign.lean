import ProfileInference.PanelTarget

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Conditional laws at given latent characteristics and five covariates.
All population calculations below use iterated integrals. -/
structure Design (Ω : Type*) [MeasurableSpace Ω] where
  P : Profile → Measure Ω
  prob : ∀ z, IsProbabilityMeasure (P z)
  W : Profile → Time → Ω → ℝ
  ε : Profile → Time → Ω → ℝ
  assign : ∀ z, Assignment (P z) (W z) (propensity z.1)
  noise : ∀ z i, Integrable (ε z i) (P z)
  zero : ∀ z i, ∫ t, ε z i t ∂P z = 0
  cross : ∀ z i j, ∫ t, dm (W z) i t * ε z j t ∂P z = 0

namespace Design
variable (H : Design Ω)

def Y (z : Profile) := response (H.W z) (fun j => alpha z.1 + covariate z j) (tau z) (H.ε z)
def D (z : Profile) := dm (H.W z)
def R (z : Profile) := dm (H.Y z)

theorem errorInt (z : Profile) (i j : Time) :
    Integrable (fun t => H.D z i t*H.ε z j t) (H.P z) := by
  have h := H.assign z
  have := H.prob z
  have e (k) : Integrable (fun t => H.ε z j t * H.W z k t) (H.P z) := by
    apply (H.noise z j).mul_bdd (c := 1) (h.meas k).aestronglyMeasurable
    filter_upwards with t
    rcases h.binary k t with a|a <;> simp [a]
  simp_rw [mul_comm (H.D z i _),D,dm,within,bar,mul_sub,← mul_div_assoc,Finset.mul_sum]
  exact (e i).sub ((integrable_finsetSum Finset.univ (fun k _ => e k)).div_const _)

theorem yInt (z : Profile) (j : Time) : Integrable (H.Y z j) (H.P z) := by
  have := H.prob z
  exact ((integrable_const _).add (((H.assign z).int j).mul_const (tau z j))).add (H.noise z j)

theorem yMean (z : Profile) (j : Time) : (∫ t, H.Y z j t ∂H.P z) =
    alpha z.1 + covariate z j + propensity z.1*tau z j := by
  have := H.prob z
  have w := ((H.assign z).int j).mul_const (tau z j)
  unfold Y response
  erw [integral_add ((integrable_const _).add w) (H.noise z j),
    integral_add (integrable_const _) w,integral_mul_const,(H.assign z).mean,H.zero]
  simp

theorem rMean (z : Profile) (i : Time) :
    (∫ t, H.R z i t ∂H.P z) = (1+propensity z.1)*dev i z.2 := by
  have := H.prob z
  have e := centerIntegral (P := H.P z) (fun _ => 1) (H.Y z) i
    (fun j => by simpa using H.yInt z j)
  simp only [one_mul,H.yMean] at e
  rw [R,e,← withinX]
  simp [within,bar,tau,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

variable (i : Time) (b : BLP.OOB.Column ℝ)

theorem treatment (z : Profile) : (∫ t, H.D z i t ∂H.P z) = 0 := by
  have := H.prob z
  exact (H.assign z).zero i

theorem outcome :
    (∫ z, b.x (dev i z.2)*(∫ t, H.R z i t ∂H.P z) ∂profiles) =
      ∫ u, b.x (dev i u)*outcomeMean (dev i u) ∂shocks := by
  simp_rw [H.rMean]
  exact outcomeAt i b

theorem variance :
    (∫ z, b.x (dev i z.2)*(∫ t, (H.D z i t)^2 ∂H.P z) ∂profiles) =
      v * ∫ u, b.x (dev i u) ∂shocks := by
  have e (z) : (∫ t, (H.D z i t)^2 ∂H.P z) = varianceAt 5 (propensity z.1) := by
    have := H.prob z
    exact (H.assign z).dmSquare i
  simp_rw [e]
  exact localVariance b i

theorem covariance :
    (∫ z, b.x (dev i z.2)*(∫ t, H.D z i t*H.R z i t ∂H.P z) ∂profiles) =
      v * ∫ u, b.x (dev i u)*slope (dev i u) ∂shocks := by
  have e (z) : (∫ t, H.D z i t*H.R z i t ∂H.P z) =
      varianceAt 5 (propensity z.1)*localSlope (tau z) i := by
    have := H.prob z
    exact (H.assign z).outcome _ _ _ i (by decide) (H.errorInt z i) (H.cross z i)
  simp_rw [e]
  exact localMoment b i

end Design

end
end CausalEconometrics.Panel
