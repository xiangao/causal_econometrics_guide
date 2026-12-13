import ProfileInference.IPTWClip

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.IPTW
noncomputable section

open Influence

variable {x z : ℕ → ℝ} {y : ℕ → ℕ → ℝ} {u : ℕ → ℝ} {q m : ℝ}

/-- Pathwise assumptions for a cell indicator or a cell indicator
times the observed outcome. The same rows may be used to fit weights. -/
structure Moments (z x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (q m : ℝ) : Prop where
  oracle : Tendsto (fun n => weighted n z x q) atTop (𝓝 m)
  first : ∃ a, Tendsto (fun n => scoreMean n (fun i => |z i|)) atTop (𝓝 a)
  fit : Tendsto (fun n => loss n z x (y n)) atTop (𝓝 0)

theorem fitted (cap : Tendsto u atTop (𝓝 q)) (h : Moments z x y q m) :
    Tendsto (fun n => weighted n z (y n) (u n)) atTop (𝓝 m) := by
  obtain ⟨a,l⟩ := h.first
  have t : Tendsto (fun _ : ℕ => q) atTop (𝓝 q) := tendsto_const_nhds
  have e := ((l.mul (t.sub cap).abs).add h.fit).const_mul (exp (q+1))
  simp only [sub_self,abs_zero,mul_zero,add_zero] at e
  have bound : ∀ᶠ n in atTop, |weighted n z x q - weighted n z (y n) (u n)| ≤
      exp (q+1) * (scoreMean n (fun i => |z i|) * |q-u n| + loss n z x (y n)) := by
    filter_upwards [cap.eventually_le_const (show q < q+1 by linarith)] with n hn
    exact perturb (by linarith) hn n z x (y n)
  have b := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) from tendsto_const_nhds) e
    (Eventually.of_forall (fun i => abs_nonneg _)) bound
  have d : Tendsto (fun n => weighted n z x q - weighted n z (y n) (u n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.norm_eq_abs] using b
  simpa using h.oracle.sub d

theorem cellLimit {i : ℕ → ℝ} {w : ℝ} (cap : Tendsto u atTop (𝓝 q))
    (num : Moments z x y q m) (den : Moments i x y q w) (pos : 0 < w) :
    Tendsto (fun n => weighted n z (y n) (u n) / weighted n i (y n) (u n))
      atTop (𝓝 (m/w)) :=
  (fitted cap num).div (fitted cap den) pos.ne'

end
end CausalEconometrics.IPTW
