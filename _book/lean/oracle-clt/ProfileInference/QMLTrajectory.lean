import ProfileInference.QMLPosterior
import ProfileInference.EventImpulse

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

open DynamicDID

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The first input is the impact. Subsequent inputs are innovations. -/
def path (d : ℝ) (e : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :=
  response d (fun j => e j ω) k

omit mΩ in
theorem step (d : ℝ) (e : ℕ → Ω → ℝ) (k : ℕ) :
    path d e (k+1) = d • path d e k + e (k+1) := rfl

theorem pathInt (d : ℝ) {e : ℕ → Ω → ℝ} (hi : ∀ j, Integrable (e j) P) (k : ℕ) :
    Integrable (path d e k) P := by
  induction k with
  | zero => exact hi 0
  | succ k ih => rw [step]; exact (ih.smul d).add (hi _)

/-- R uses the finite sum. Julia updates the previous posterior mean. -/
theorem posteriorTrajectory (m : MeasurableSpace Ω) (d : ℝ) {e b : ℕ → Ω → ℝ}
    (hi : ∀ j, Integrable (e j) P)
    (hb : ∀ j, P[e j | m] =ᵐ[P] b j) (k : ℕ) :
    P[path d e k | m] =ᵐ[P] path d b k := by
  let : MeasurableSpace Ω := mΩ
  induction k with
  | zero => exact hb 0
  | succ k ih =>
    rw [step,step]
    have h := condExp_add ((pathInt d hi k).smul d) (hi (k+1)) m
    filter_upwards [h,condExp_smul (μ := P) d (path d e k) m,ih,hb (k+1)] with ω h1 h2 h3 h4
    simp only [Pi.add_apply,Pi.smul_apply] at h1 h2 ⊢
    rw [h1,h2,h3,h4]

theorem posteriorSum (m : MeasurableSpace Ω) (d : ℝ) {e b : ℕ → Ω → ℝ}
    (hi : ∀ j, Integrable (e j) P)
    (hb : ∀ j, P[e j | m] =ᵐ[P] b j) (k : ℕ) :
    P[path d e k | m] =ᵐ[P] fun ω => ∑ j ∈ range (k+1), d^(k-j) * b j ω := by
  let : MeasurableSpace Ω := mΩ
  filter_upwards [posteriorTrajectory m d hi hb k] with ω hω
  rw [hω,path,expansion]

end
end CausalEconometrics.EventQML
