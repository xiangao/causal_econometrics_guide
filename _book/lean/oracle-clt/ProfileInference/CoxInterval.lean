import ProfileInference.CoxProjection

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {D : Design Z J} {U : ℕ → Ω → Z}
  {b : J → ℝ} {r : ℕ → Ω → ℕ → ℝ}

def computed (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ)
    (n : ℕ) (ω : Ω) := D.hessian (fun i => U i ω) (r n ω) n

def residual (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ)
    (T : ℕ → Ω → J → ℝ) (n : ℕ) (ω : Ω) :=
  D.scoreAt U r (T n ω) n ω

def Stable (D : Design Z J) (μ : Measure Ω) (U : ℕ → Ω → Z)
    (r : ℕ → Ω → ℕ → ℝ) (b : J → ℝ) (H : Matrix J J ℝ) :=
  ∀ᵐ ω ∂μ, ∀ u : ℕ → J → ℝ, Tendsto u atTop (𝓝 b) →
    Tendsto (fun n => D.computed U r n ω (u n)) atTop (𝓝 H)

structure Solution (D : Design Z J) (μ : Measure Ω) (U : ℕ → Ω → Z)
    (r : ℕ → Ω → ℕ → ℝ) (b : J → ℝ) (T : ℕ → Ω → J → ℝ) : Prop where
  valid : ∀ᵐ ω ∂μ, ∀ n, Valid (r n ω) n
  meas : ∀ n j, Measurable (fun ω => T n ω j)
  scores : ∀ n j, Measurable (fun ω => D.scoreAt U r b n ω j)
  observed : ∀ n, Measurable (fun ω j k => D.computed U r n ω (T n ω) j k)
  limit : ∀ᵐ ω ∂μ, Tendsto (fun n => T n ω) atTop (𝓝 b)
  accurate : ∀ᵐ ω ∂μ, Tendsto (fun n => normalized (D.residual U r T) n ω) atTop (𝓝 0)

variable [DecidableEq J] {H : Matrix J J ℝ} {T : ℕ → Ω → J → ℝ}

def standardError (D : Design Z J) (U : ℕ → Ω → Z) (r : ℕ → Ω → ℕ → ℝ)
    (T : ℕ → Ω → J → ℝ) (j : J) :=
  se (fun n ω => D.computed U r n ω (T n ω)) j

theorem Solution.normal (f : D.Solution μ U r b T)
    (order : D.SequentialLaw μ U r b) (agree : D.Matches μ U r b H)
    (info : D.Stable μ U r b H) (rank : H.det ≠ 0) (symm : H.IsSymm) (j : J) :
    TendstoInDistribution (statistic T b j) atTop id (fun _ => μ)
      (gaussianReal 0 (H⁻¹ j j).toNNReal) := by
  apply inference rank b T (D.scoreAt U r b) (D.residual U r T) (D.computed U r)
    f.meas f.scores f.limit f.accurate _ info (coordinate order agree) j
    (leading order agree rank symm j)
  filter_upwards [f.valid] with ω v
  exact fun n j => D.secant (fun i => U i ω) (v n) b (T n ω) j

theorem Solution.interval (f : D.Solution μ U r b T)
    (order : D.SequentialLaw μ U r b) (agree : D.Matches μ U r b H)
    (info : D.Stable μ U r b H) (rank : H.det ≠ 0) (symm : H.IsSymm)
    (j : J) (p : 0 < H⁻¹ j j) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits μ (fun n ω => T n ω j) (D.standardError U r T j) (b j)
      (Real.sqrt (H⁻¹ j j)) z ∧
    Tendsto (fun n => μ {ω | exp (b j) ∈ Set.Icc
      (exp (T n ω j - z * D.standardError U r T j n ω))
      (exp (T n ω j + z * D.standardError U r T j n ω))})
        atTop (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  have l : ∀ᵐ ω ∂μ, Tendsto (fun n => D.computed U r n ω (T n ω)) atTop (𝓝 H) := by
    filter_upwards [info,f.limit] with ω h t
    exact h _ t
  have w := wald rank (A := fun n ω => D.computed U r n ω (T n ω)) f.observed l j p
    (fun n ω => T n ω j) (b j) (f.normal order agree info rank symm j) z hz
  refine ⟨w,?_⟩
  simp_rw [hazardInterval]
  exact w.2.2

end Design

end
end CausalEconometrics.Cox
