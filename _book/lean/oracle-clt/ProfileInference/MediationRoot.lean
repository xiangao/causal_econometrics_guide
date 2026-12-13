import ProfileInference.MediationRay

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open Influence ATT Metric Cox
namespace Logistic
variable {Ω Z J : Type} [MeasurableSpace Z] [MeasurableSpace Ω] [Fintype J]
  {μ : Measure Ω} {P : Measure Z} {U : ℕ → Ω → Z} {X : Z → J → ℝ}
  {b c : J → ℝ} {Y : Z → ℝ}
  {fit : ℕ → Ω → J → ℝ}
def Accurate (μ : Measure Ω) (X : Z → J → ℝ) (Y : Z → ℝ)
    (U : ℕ → Ω → Z) (fit : ℕ → Ω → J → ℝ) :=
  ∀ᵐ ω ∂μ, Tendsto (fun n => size (gradient X Y U n ω (fit n ω))) atTop (𝓝 0)

theorem Target.consistent (h : Target P X Y b) (data : Sample μ P U)
    (g : Accurate μ X Y U fit) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => fit n ω) atTop (𝓝 b) := by
  have u (k : ℕ) := positiveCompact (F := change X b) data (isCompact_sphere b (step k))
    (fun c _ => ⟨_,h.regular c⟩)
    (fun c p => h.positive (dist_pos.mp ((stepPos k).trans_eq (mem_sphere.mp p).symm)))
    (e := fun n ω => (size (gradient X Y U n ω (fit n ω)) +
      size (gradient X Y U n ω b))*step k) (by
        filter_upwards [g,h.atTruth data] with ω v a
        simpa only [add_zero,zero_mul] using (v.add a).mul_const (step k))
  filter_upwards [ae_all_iff.mpr u] with ω l
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt e
  filter_upwards [l k] with n a
  exact (inside X Y U n ω b (fit n ω) (stepPos k) a).trans hk

end Logistic

end
end CausalEconometrics.Mediation
