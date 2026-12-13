import ProfileInference.GatesNoise

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}
variable {S τ : Z → ℝ} {A : Tail μ S τ}
namespace Selection
variable {L : Selection P A}

omit [IsProbabilityMeasure μ] in
theorem rowError (h : Small P (L.fit U F))
    (sig : Small P (L.signal U)) (noise : Small P (L.noise U)) :
    Small P (fun n i t => L.row F n i t - A.oracle (U i t)) := by
  simp only [split]
  exact ((h.add sig).add noise).add L.smallAdjust

/-- The estimated boundary enters the variance. Its contribution to
the point estimate cancels in every sample. -/
theorem expansion (s : Sample P μ U) (mf : ∀ n i, Measurable (F n i))
    (h : Small P (L.fit U F)) (sig : Small P (L.signal U))
    (noise : Small P (L.noise U)) :
    Expansion P μ U A.influence (L.total F) (demean (L.row F)) A.target := by
  have e := rowError h sig noise
  have m := L.mf
  have a := L.avgMeas
  have mc := L.mc
  have mr (n i) : Measurable (L.row F n i) := by unfold row; fun_prop
  rw [← L.samePoint]
  exact meanExpansion s A.measurable A.moment A.center mr e.first e.second

structure Accuracy (L : Selection P A) (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) where
  meas : ∀ n i, Measurable (F n i)
  estimate : Small P (L.fit U F)
  band : L.Band U
  residuals : L.Residuals U

theorem Accuracy.limit (a : L.Accuracy U F) (s : Sample P μ U) :
    Expansion P μ U A.influence (L.total F) (demean (L.row F)) A.target :=
  expansion s a.meas a.estimate (Band.smallSignal s a.band) (smallNoise s a.band a.residuals)

variable {B : Tail μ S τ} {H : Selection P B}

def group (L : Selection P A) (H : Selection P B) (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  (H.total F n t - L.total F n t) / (B.p-A.p)

def rows (L : Selection P A) (H : Selection P B) (F : ℕ → ℕ → Ω → ℝ)
    (n i : ℕ) (t : Ω) :=
  (demean (H.row F) n i t - demean (L.row F) n i t) / (B.p-A.p)

def effect (A B : Tail μ S τ) := (B.target-A.target)/(B.p-A.p)
def score (A B : Tail μ S τ) (z : Z) := (B.influence z - A.influence z)/(B.p-A.p)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem actualMean (L : Selection P A) (H : Selection P B) (F : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (t : Ω) (exactMass : avg H.flag n t - avg L.flag n t = B.p-A.p) :
    group L H F n t =
      (∑ i ∈ Finset.range n, (H.flag n i t-L.flag n i t)*F n i t) /
        (∑ i ∈ Finset.range n, (H.flag n i t-L.flag n i t)) := by
  rw [group,← exactMass]
  simp only [total,avg,scoreMean,sub_mul,Finset.sum_sub_distrib,← sub_div]
  by_cases hn : n = 0
  · simp [hn]
  exact div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0) _ _

theorem groupExpansion (s : Sample P μ U) (a : L.Accuracy U F) (b : H.Accuracy U F) :
    Expansion P μ U (score A B) (group L H F) (rows L H F) (effect A B) := by
  have e := (b.limit s).combine s.meas (a.limit s) (B.p-A.p)⁻¹ (-(B.p-A.p)⁻¹)
  have eq (x y d : ℝ) : d⁻¹*x + -d⁻¹*y = (x-y)/d := by ring
  simp only [eq] at e
  exact e

end Selection

end
end CausalEconometrics.Gates
