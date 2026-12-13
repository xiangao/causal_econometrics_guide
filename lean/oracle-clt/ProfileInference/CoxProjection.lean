import ProfileInference.CoxOrder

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

def SequentialLaw (D : Design Z J) (μ : Measure Ω) (U : ℕ → Ω → Z)
    (r : ℕ → Ω → ℕ → ℝ) (b : J → ℝ) :=
  ∀ d : J → ℝ, ∃ (o : ∀ n, Ω → Order n) (B : ℕ → Ω → ℝ),
    (∀ n, Sequential.Centered μ n (D.increment U r b d n (o n)) (B n)) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n => B n ω) atTop (𝓝 0)

def Matches (D : Design Z J) (μ : Measure Ω) (U : ℕ → Ω → Z)
    (r : ℕ → Ω → ℕ → ℝ) (b : J → ℝ) (H : Matrix J J ℝ) :=
  ∀ d : J → ℝ, ∀ᵐ ω ∂μ, Tendsto (fun n => D.second U r b d n ω) atTop
    (𝓝 (d ⬝ᵥ H *ᵥ d))

variable {H : Matrix J J ℝ} (order : D.SequentialLaw μ U r b) (agree : D.Matches μ U r b H)
include order agree

theorem projection (d : J → ℝ) :
    TendstoInDistribution (D.direction U r b d) atTop id (fun _ => μ)
      (gaussianReal 0 (d ⬝ᵥ H *ᵥ d).toNNReal) := by
  obtain ⟨o,B,c,l⟩ := order d
  have m (n) : Measurable (D.direction U r b d n) := by
    have e : D.direction U r b d n =
        (fun ω => ∑ i ∈ range n, D.increment U r b d n (o n) i ω) :=
      funext fun ω => (D.rearrange U r b d n (o n) ω).1.symm
    rw [e]
    exact Finset.measurable_sum _ fun i hi => (c n).mx i (mem_range.mp hi)
  obtain ⟨ω,h⟩ := (agree d).exists
  have p := ge_of_tendsto h (Eventually.of_forall fun n => by unfold second scoreMean; positivity)
  refine Sequential.normal _ m _ B _ p c (Eventually.of_forall fun w n =>
    (D.rearrange U r b d n (o n) w).1) l ?_
  filter_upwards [agree d] with w hw
  exact hw.congr (fun n => (D.rearrange U r b d n (o n) w).2.symm)

variable [DecidableEq J]

theorem coordinate (j : J) : ∃ v, TendstoInDistribution
    (fun n ω => normalized (D.scoreAt U r b) n ω j) atTop id (fun _ => μ)
      (gaussianReal 0 v) := by
  have eq : D.direction U r b (Pi.single j 1) =
      (fun n ω => normalized (D.scoreAt U r b) n ω j) := by
    funext n ω
    exact dotProduct_single_one _ _
  have h := projection order agree (Pi.single j 1)
  rw [eq] at h
  exact ⟨_,h⟩

theorem leading (rank : H.det ≠ 0) (symm : H.IsSymm) (j : J) :
    TendstoInDistribution (fun n ω => (H⁻¹ *ᵥ normalized (D.scoreAt U r b) n ω) j)
      atTop id (fun _ => μ) (gaussianReal 0 (H⁻¹ j j).toNNReal) := by
  have eq : D.direction U r b (H⁻¹ j) =
      (fun n ω => (H⁻¹ *ᵥ normalized (D.scoreAt U r b) n ω) j) := by
    funext n ω
    exact dotProduct_comm _ _
  have l := projection order agree (H⁻¹ j)
  have e : H *ᵥ (H⁻¹ j) = Pi.single j 1 := by
    have a : H⁻¹ j = H⁻¹ *ᵥ Pi.single j 1 := by
      ext k
      rw [Matrix.mulVec_single_one]
      exact symm.inv.apply _ _
    rw [a,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr rank),Matrix.one_mulVec]
  rw [eq,e,dotProduct_single_one] at l
  exact l

end Design

end
end CausalEconometrics.Cox
