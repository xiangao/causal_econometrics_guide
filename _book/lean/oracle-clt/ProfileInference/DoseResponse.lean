import ProfileInference.DoseWindow

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : Study Ω}

/-- Only used below where the population window limit exists. -/
def curve (L : Measure Record) (d : ℝ) := limUnder (𝓝[>] 0) (smoothGap L d)

namespace Study
def treatedLaw (M : Study Ω) (μ : Measure ℝ) :=
  (μ ⊗ₘ M.K).restrict (pos ×ˢ (univ : Set Ω))

theorem Regular.averageResponse (h : M.Regular μ) {d : ℝ} {S : Set ℝ} (hs : S ∈ 𝓝 d)
    (slope : ℝ → ℝ × Ω → ℝ) (B : ℝ × Ω → ℝ)
    (meas : AEStronglyMeasurable (slope d) (M.treatedLaw μ))
    (int : Integrable B (M.treatedLaw μ))
    (bound : ∀ᵐ z ∂M.treatedLaw μ, ∀ a ∈ S, ‖slope a z‖ ≤ B z)
    (deriv : ∀ᵐ z ∂M.treatedLaw μ, ∀ a ∈ S,
      HasDerivAt (fun t => M.post t z) (slope a z) a) :
    HasDerivAt (M.ate μ) ((∫ z, slope d z ∂M.treatedLaw μ) / μ.real pos) d := by
  let F := fun a (z : ℝ × Ω) => M.post a z - M.post 0 z
  have hi (a) : Integrable (F a) (M.treatedLaw μ) := by
    have e : F a = M.change a - M.change 0 := by ext; simp [F,change]
    rw [e]
    exact ((h.fixed a).sub (h.fixed 0)).restrict
  have hd : ∀ᵐ z ∂M.treatedLaw μ, ∀ a ∈ S, HasDerivAt (fun t => F t z) (slope a z) a := by
    filter_upwards [deriv] with z hz
    exact fun a ha => (hz a ha).sub_const _
  have diff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := slope) hs (Eventually.of_forall fun a => (hi a).aestronglyMeasurable)
    (hi d) meas bound int hd
  apply (diff.2.div_const (μ.real pos)).congr_of_eventuallyEq
  exact Eventually.of_forall fun a => h.population a

theorem Regular.curveSlope (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    (sp : M.strong μ) {d m : ℝ} (hs : ∀ᶠ a in 𝓝 d, Reached μ a)
    (hc : ∀ᶠ a in 𝓝 d, ContinuousAt (M.ate μ) a) (hd : HasDerivAt (M.ate μ) m d) :
    HasDerivAt (curve (M.law μ)) m d := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [hs,hc] with a ha ca
  exact (h.recoverATE s p sp ha ca).limUnder_eq

end Study

end
end CausalEconometrics.ContinuousDiD
