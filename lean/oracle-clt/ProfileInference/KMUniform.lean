import ProfileInference.KMMark
import ProfileInference.BLPGram

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Influence ATT

def Uniform (F : Curve) (J : ℕ → Curve) (τ : ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc 0 τ, CloseAt F (J n) ε x

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω}
  {U : ℕ → Ω → Z} {y w : Z → ℝ}

theorem finite (data : Sample μ P U) (m : Measurable y) (a : Measurable w)
    (i : Integrable w P) (s : Finset ℝ) {ε : ℝ} (e : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ t ∈ s, CloseAt (law P y w)
      (empirical n (fun j => y (U j ω)) (fun j => w (U j ω))) ε t := by
  have each (t : ℝ) (b : Bool) := BLP.Model.strong data (markMeas m a t b) (markInt m i t b)
  have both (t) := ae_all_iff.mpr (each t)
  filter_upwards [(ae_ball_iff s.countable_toSet).mpr (fun t _ => both t)] with ω hw
  apply (eventually_all_finset s).mpr
  intro t ht
  have k (b : Bool) := (Metric.tendsto_nhds.mp (hw t ht b)) ε e
  filter_upwards [k true,k false] with n hn ho
  intro b
  cases b
  · exact (Real.dist_eq _ _ ▸ ho : |_-_| < ε).le
  exact (Real.dist_eq _ _ ▸ hn : |_-_| < ε).le

/-- Uniform weighted empirical distribution convergence under just
an integrable nonnegative mark. Ties need no continuity assumption. -/
theorem uniformLaw (data : Sample μ P U) (m : Measurable y) (a : Measurable w)
    (i : Integrable w P) (p : ∀ z, 0 ≤ w z) (τ : ℝ) :
    ∀ᵐ ω ∂μ, Uniform (law P y w)
      (fun n => empirical n (fun j => y (U j ω)) (fun j => w (U j ω))) τ := by
  have atScale (k : ℕ) :
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ x ∈ Set.Icc 0 τ, CloseAt (law P y w)
        (empirical n (fun j => y (U j ω)) (fun j => w (U j ω))) (1/((k:ℝ)+1)) x := by
    have e : 0 < 1/((k:ℝ)+1) := by positivity
    obtain ⟨s,h⟩ := brackets (lawOrder m i p) τ (fun t => sides m i t false)
      (fun t => sides m i t true) e
    filter_upwards [finite data m a i s (half_pos e)] with ω hw
    filter_upwards [hw] with n hn
    exact h _ (empOrder n (fun _ => p _)) hn
  filter_upwards [ae_all_iff.mpr atScale] with ω hw
  intro ε e
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt e
  filter_upwards [hw k] with n hn
  intro x hx b
  exact (hn x hx b).trans hk.le

end
end CausalEconometrics.KM
