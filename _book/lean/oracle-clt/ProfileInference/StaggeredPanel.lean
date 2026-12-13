import ProfileInference.StaggeredMean

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

namespace Model

variable {Ω I T G J Z : Type} {path full : MeasurableSpace Ω}
  [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype T] [Fintype J] (M : Model Ω T G J)

def panel (f : I → Ω) : Design I T G J :=
  ⟨M.group ∘ f, M.active, M.x ∘ f, M.clock⟩

def target (μ : Measure Ω) (m : MeasurableSpace Ω) (δ : Option G → T → J → ℝ)
    (f : I → Ω) : (M.panel f).Params :=
  (μ[M.C | m] ∘ f, M.γ, 0, (M.panel f).restrictSlope δ)

def meanRow (μ : Measure Ω) (m : MeasurableSpace Ω) (t : T) := μ[M.observed t | m]

/-- A common set of probability one works for every date and any finite
selection of paths from the set. The slopes coincide with means on
positive-mass cohorts. -/
theorem panelMean (r : M.Regular P path full) (hc : M.cohortInfo ≤ path) (I : Type) :
    ∃ (δ : Option G → T → J → ℝ) (B : Set Ω), (∀ᵐ ω ∂P, ω ∈ B) ∧
      (∀ g t j, 0 < P.real {ω | M.group ω = g} →
        δ g t j = (∫ ω in {ω | M.group ω = g}, M.B t j ω ∂P) / P.real {ω | M.group ω = g}) ∧
      ∀ f : I → Ω, (∀ i, f i ∈ B) → ∀ it : I × T,
        M.meanRow P path it.2 (f it.1) =
          (M.panel f).matrix false (M.target P path δ f) it := by
  obtain ⟨δ,hd⟩ := M.cohortVersion P
  let B := {ω | ∀ t, M.meanRow P path t ω =
    M.toDesign.signal (M.toDesign.restrictSlope δ) ω t + M.γ t + P[M.C | path] ω}
  refine ⟨δ,B, ae_all_iff.mpr (fun t => M.regression r δ hd t), ?_, ?_⟩
  · exact fun g t j => M.cohortMean (hc.trans (r.nested.trans r.sub)) t j
      (r.slope t j) δ (hd t j) g
  · rintro f hf ⟨i,t⟩
    change M.meanRow P path t (f i) = (M.panel f).predict false (M.target P path δ f) (i,t)
    rw [hf i t]
    change _ = P[M.C | path] (f i) + M.γ t + 0 * M.clock t +
      M.toDesign.signal (M.toDesign.restrictSlope δ) (f i) t
    ring

/-- Apply the population result to a fixed design. Conditioning on other
units' paths must preserve the individual outcome means. -/
theorem panelEstimate [Fintype I] (r : M.Regular P path full) (hc : M.cohortInfo ≤ path)
    (Q : Measure Z) [IsProbabilityMeasure Q] :
    ∃ (δ : Option G → T → J → ℝ) (B : Set Ω), (∀ᵐ ω ∂P, ω ∈ B) ∧
      (∀ g t j, 0 < P.real {ω | M.group ω = g} →
        δ g t j = (∫ ω in {ω | M.group ω = g}, M.B t j ω ∂P) / P.real {ω | M.group ω = g}) ∧
      ∀ f : I → Ω, (∀ i, f i ∈ B) → (M.panel f).Anchors false → (M.panel f).CellRank →
        ∀ Y : Z → I × T → ℝ, (∀ it, Integrable (fun z => Y z it) Q) →
        (∀ it : I × T, (∫ z, Y z it ∂Q) = M.meanRow P path it.2 (f it.1)) →
        ∀ (S : Finset (M.panel f).Cell) (j : J),
        (∫ z, (M.panel f).contrast false S j (Y z) ∂Q) =
          (M.panel f).aggregate S ((M.panel f).restrictSlope δ) j := by
  obtain ⟨δ,B,hB,hd,hm⟩ := M.panelMean r hc I
  refine ⟨δ,B,hB,hd,?_⟩
  intro f hf a rank Y hi hy S j
  rw [(M.panel f).aggregateUnbiased a rank (M.target P path δ f) Y hi
    (fun it => (hy it).trans (hm f hf it)) S j, (M.panel f).unitPeriodMean]
  rfl

end Model

end
end CausalEconometrics.Staggered
