import ProfileInference.DoubleRobust
import ProfileInference.IPWRAInfluence
import ProfileInference.NineNinetyNine
import ProfileInference.TableVariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.IPWRA
open Regression ProfileInference
noncomputable section

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {z : I → J → ℝ} {x : I → K → ℝ} {a p y : I → ℝ}

def secondMoment (z : I → J → ℝ) (x : I → K → ℝ) (a y p : I → ℝ) :=
  ∑ i, p i * (influence z x a y p i)^2

theorem Model.near (h : Model z x a p) : ∀ᶠ q in 𝓝 p, Model z x a q := by
  have pos : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (h.positive i))
  filter_upwards [pos,h.toDesign.toLogistic.localFit.2,
    h.smokers.smoothGram.continuousAt.eventually h.treatedRank.eventually_nhds,
    h.nonsmokers.smoothGram.continuousAt.eventually h.controlRank.eventually_nhds]
    with q hq eq ht hc
  exact ⟨⟨⟨hq,h.rank,_,eq⟩,h.binary,h.treated,h.untreated⟩,ht,hc⟩

variable [LinearOrder I] [LocallyFiniteOrderBot I]

omit [LocallyFiniteOrderBot I] in
theorem Model.varianceEq (h : Model z x a p) (y : I → ℝ) :
    secondMoment z x a y =ᶠ[𝓝 p] Bootstrap.deltaVariance (effect z x a y) := by
  filter_upwards [h.near] with q hq
  exact Finset.sum_congr rfl fun i _ => by rw [hq.contamination]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ}

/-- The full first-order sampling law, its conditional bootstrap analogue,
the studentized interval, and the two percentile rules with 999 draws. -/
def Inference (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → ℝ) (p : I → ℝ)
    (F V : (I → ℝ) → ℝ) (θ : ℝ) :=
  let law := gaussianReal 0 (V p).toNNReal
  TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (Bootstrap.fitted U p F n ω - θ))
    atTop id (fun _ => P) law ∧
  Bootstrap.Consistent P (Bootstrap.kernel P U p F) law ∧
  Influence.WaldLimits P (Bootstrap.fitted U p F) (Bootstrap.analyticSE U p V) θ
    (Real.sqrt (V p)) 1.96 ∧
  Bootstrap.Intervals999 (Bootstrap.repeated P 999) θ (Bootstrap.samples 999 U p F) law

theorem Inference.ofSmooth {F V : (I → ℝ) → ℝ}
    (sample : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (sm : ContDiffAt ℝ 1 F p) (agree : V =ᶠ[𝓝 p] Bootstrap.deltaVariance F)
    (pos : 0 < V p) : Inference P U p F V (F p) := by
  have var := agree.eq_of_nhds
  have spread := sample.deltaSpread hp F
  rw [← var] at spread
  have nz := ne_of_eq_of_ne spread (Real.toNNReal_pos.mpr pos).ne'
  have clt := sample.samplingLimit hp sm
  rw [← var] at clt
  have cond := Bootstrap.localConsistency sample hp sm
  have cov := Bootstrap.smooth999 sample hp sm nz
  rw [spread] at cond cov
  exact ⟨clt,cond,sample.wald hp sm agree pos _ (by norm_num),cov⟩

theorem Model.inference (h : Model z x a p)
    (sample : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (pos : 0 < secondMoment z x a y p) :
    Inference P U p (effect z x a y) (secondMoment z x a y) (effect z x a y p) :=
  Inference.ofSmooth sample hp (h.smoothEffect y) (h.varianceEq y) pos

variable {H : Type*} [Fintype H] [DecidableEq H] {f : I → H}
    {m₁ m₀ : H → ℝ}

/-- Chapter 6, ipwra-bootstrap. The identified target is the standardized
conditional mean contrast when either working specification is correct. -/
theorem birthweightInference (sample : Bootstrap.UniformSeeds P U) (hp : Bootstrap.Weights p)
    (z : H → J → ℝ) (x : H → K → ℝ) (h : Model (z ∘ f) (x ∘ f) a p)
    (overlap : ∀ u, 0 < Bootstrap.total (Bootstrap.selected f a u) p ∧
      0 < Bootstrap.total (Bootstrap.selected f (1-a) u) p)
    (one : Includes x 1) (tr : CellMeans f a y p m₁) (co : CellMeans f (1-a) y p m₀)
    (correct : (∃ d, ∀ u, prob z d u = Bootstrap.propensity f a u p) ∨
      (Includes x m₁ ∧ Includes x m₀))
    (pos : 0 < secondMoment (z ∘ f) (x ∘ f) a y p) :
    Inference P U p (effect (z ∘ f) (x ∘ f) a y) (secondMoment (z ∘ f) (x ∘ f) a y)
      (target f m₁ m₀ p) := by
  rw [← h.identify overlap one tr co correct]
  exact h.inference sample hp pos

end
end CausalEconometrics.IPWRA
