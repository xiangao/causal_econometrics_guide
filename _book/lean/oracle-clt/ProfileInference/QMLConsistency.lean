import ProfileInference.QMLCompact
import ProfileInference.QMLSample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {I T Θ Ω : Type} [Fintype I] [Fintype T] [MeasurableSpace Ω]
  [TopologicalSpace Θ] [CompactSpace Θ] [FirstCountableTopology Θ]
  {P : Measure Ω}

/-- The data for one independent unit can include lagged outcomes and
indicators for a finite set of timing strata. All rows of one unit may
be dependent. An approximate fit need only compete with the truth. -/
theorem consistent (D : Design Θ I T) (θ : Θ)
    (ha : ∀ t i, Continuous (fun b => D.row b t i))
    (hv : ∀ t, Continuous (fun b => D.variance b t))
    (X : ℕ → Ω → I → ℝ) (h : ∀ i, MemLp (fun ω => X 0 ω i) 2 P)
    (hi : iIndepFun X P) (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hm : D.Valid (population P (X 0)) θ)
    (hid : ∀ b, (∀ t, D.variance θ t = D.variance b t ∧
      D.excess (population P (X 0)) θ b t = 0) → b = θ)
    (fit : ℕ → Ω → Θ) (err : ℕ → Ω → ℝ)
    (he : ∀ᵐ ω ∂P, Tendsto (fun n => err n ω) atTop (𝓝 0))
    (hf : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      D.average X ω n (fit n ω) ≤ D.average X ω n θ + err n ω) :
    ∀ᵐ ω ∂P, Tendsto (fun n => fit n ω) atTop (𝓝 θ) := by
  filter_upwards [sampleLimit h hi hd,he,hf] with ω hω e f
  apply argmin D.loss (D.smooth ha hv) (fun b hb => hid b (Design.equality hm hb)) hω e
  simpa only [Design.objective] using f

end
end CausalEconometrics.EventQML
