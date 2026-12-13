import ProfileInference.CountIVWithin

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.CountIV
noncomputable section

open Influence

variable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Invert the unit-level mean test at every candidate slope. -/
def accepted (X : ℝ → ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) : Set ℝ :=
  {a | 0 ∈ Set.Icc (scoreMean n (fun i => X a i ω) - z*scoreSE n (fun i => X a i ω))
    (scoreMean n (fun i => X a i ω) + z*scoreSE n (fun i => X a i ω))}

/-- Pointwise coverage requires the CLT for the moment at truth only.
In particular no derivative or positive first-stage strength is assumed. -/
theorem coverage (X : ℝ → ℕ → Ω → ℝ) (a z : ℝ) (hz : 0 ≤ z)
    (center : ∫ ω, X a 0 ω ∂P = 0) (moment : MemLp (X a 0) 2 P)
    (indep : iIndepFun (X a) P) (ident : ∀ i, IdentDistrib (X a i) (X a 0) P P)
    (σ : NNReal) (positive : 0 < σ) (variance : Var[X a 0; P] = (σ : ℝ)^2) :
    Tendsto (fun n => P {ω | a ∈ accepted X z n ω}) atTop
      (𝓝 (gaussianReal 0 1 (Set.Icc (-z) z))) := by
  apply fittedRowCoverage P (X a) moment indep ident 0 z hz center σ positive variance
    (fun _ => X a) (fun _ i => (ident i).aemeasurable_fst)
  · simp [scoreMean]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  · simp [scoreMean]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)

/-- Scores with affine dependence on q = exp(-a). -/
def affine (A B : ℕ → ℝ) (q : ℝ) (i : ℕ) := A i + q*B i

theorem affineMean (A B : ℕ → ℝ) (n : ℕ) (q : ℝ) :
    scoreMean n (affine A B q) = scoreMean n A + q*scoreMean n B := by
  simp only [scoreMean,affine,sum_add_distrib,← mul_sum]
  ring

def product (A B : ℕ → ℝ) (n : ℕ) :=
  scoreMean n (fun i => A i*B i) - scoreMean n A * scoreMean n B

theorem affineSpread (A B : ℕ → ℝ) (n : ℕ) (q : ℝ) :
    scoreSpread n (affine A B q) = scoreSpread n A + 2*q*product A B n +
      q^2*scoreSpread n B := by
  unfold scoreSpread product
  rw [affineMean]
  have eq (i : ℕ) : (affine A B q i)^2 = (A i)^2 + 2*q*(A i*B i) + q^2*(B i)^2 := by
    unfold affine; ring
  simp only [scoreMean,eq,sum_add_distrib,← mul_sum]
  ring

end
end CausalEconometrics.CountIV
