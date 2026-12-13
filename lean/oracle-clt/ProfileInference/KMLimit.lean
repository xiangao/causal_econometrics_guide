import ProfileInference.KMPerturb

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Influence

variable {y w : ℕ → ℝ} {event : ℕ → Bool} {v : ℕ → ℕ → ℝ} {τ : ℝ}

def Consistent (x : ℕ → Rows) (F : Curve) (τ : ℝ) :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 τ, |(x n).km n t - (1-F t true)| ≤ ε

/-- Risk and event moments under the limiting weights, with no
smoothness requirement on the distribution of either time. -/
theorem path {G : ℝ → ℝ} {γ : ℝ} {F L : Curve}
    (hy : ∀ i, 0 ≤ y i) (hv : ∀ n i, i < n → 0 ≤ v n i)
    (p : 0 < γ) (g : ∀ t, γ ≤ G t)
    (factor : ∀ t ∈ Set.Icc 0 τ, 1-L t false = (1-F t false)*G t)
    (total : Tendsto (fun n => scoreMean n w) atTop (𝓝 1))
    (risk : Uniform L (fun n => empirical n y w) τ)
    (obs : Uniform F (fun n => empirical n y ((weighted y event w).mark G)) τ)
    (fit : Tendsto (fun n => deviation n w (v n)) atTop (𝓝 0)) :
    Consistent (fun n => weighted y event (v n)) F τ := by
  intro ε h
  let a := ε/3
  have ha : 0 < a := by positivity
  let b := a*γ/4
  have hb : 0 < b := by positivity
  filter_upwards [risk b hb,obs (a/2) (half_pos ha),fit.eventually_le_const hb,
    Metric.tendsto_nhds.mp total b hb] with n r o d mass
  intro t ht
  have risk' (u) (hu : u ∈ Set.Icc 0 τ) :
      |(weighted y event (v n)).r n u - (1-F u false)*G u| ≤ a*γ := by
    rw [Rows.rFormula,← factor _ hu]
    have l := transfer n y (v n) w L u b d (r _ hu) false
    have e := (meanBound n (v n) w).trans d
    rw [Real.dist_eq,abs_lt] at mass
    rw [abs_le] at e l ⊢
    simp only [weighted]
    unfold b at *
    constructor <;> linarith
  have obs' (u) (hu : u ∈ Set.Icc 0 τ) :
      CloseAt F (empirical n y ((weighted y event (v n)).mark G)) a u := by
    have e := (markBound p g y event (v n) w n).trans
      (show deviation n w (v n)/γ ≤ a/2 from (div_le_iff₀ p).mpr (by unfold b at d; linarith [mul_pos ha p]))
    simpa only [show 2*(a/2) = a by ring] using
      transfer n y _ _ F u _ e (o u hu)
  apply (Rows.bound (weighted y event (v n)) n G F p ha (hv n) (fun i _ => hy i)
    (fun u _ => g u) risk' obs' t ht).trans
  unfold a
  linarith

end
end CausalEconometrics.KM
