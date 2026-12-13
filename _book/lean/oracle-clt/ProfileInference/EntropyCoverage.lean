import ProfileInference.EntropyTarget
import ProfileInference.HCZero

open MeasureTheory
namespace CausalEconometrics.Entropy
open Bootstrap
open Influence (WaldLimits)
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [LinearOrder I]
    {x : I → J → ℝ} {a y p : I → ℝ}

def fullVariance (x : I → J → ℝ) (a y p : I → ℝ) :=
  fixedVariance x a y p + mixVariance x a y p

def fixedAverage (x : I → J → ℝ) (a y p : I → ℝ) :=
  average x a y (tilt x a) (fun _ => p)

omit [LinearOrder I] in
theorem Model.smoothFixedAverage (h : Model x a p) (y : I → ℝ) :
    ContDiffAt ℝ 1 (fixedAverage x a y p) p := by
  apply ContDiffAt.fun_div _ contDiffAt_const h.mass.ne'
  exact ContDiffAt.sum fun i _ => contDiffAt_const.mul ((h.treated.smoothM y i).sub
    ((h.controls h.localFit.1 rfl).smoothM y i))

theorem Model.fixedDelta (h : Model x a p) (y : I → ℝ) :
    fixedVariance x a y p = deltaVariance (fixedAverage x a y p) p := by
  apply Finset.sum_congr rfl
  intro i _
  rw [(Regression.direction (h.smoothFixedAverage y) _).unique
    (h.fixedRows y h.localFit.1 rfl i)]

variable {Ω H : Type*} [MeasurableSpace Ω] [LocallyFiniteOrderBot I]
    [Fintype H] [DecidableEq H] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → ℝ} {f : I → H} {m₀ : H → ℝ}

/-- Chapter 7, lm-weightit and compare-methods. The first limit holds
the averaging distribution at the population treated distribution.
The second updates it, and the third uses the fixed-row variance for
the updated estimate. All three refit the balancing weights. -/
theorem lalondeInference (sample : UniformSeeds P U) (hp : Weights p)
    (z : H → J → ℝ) (h : Model (z ∘ f) a p)
    (means : IPWRA.CellMeans f (1-a) y p m₀)
    (correct : IPWRA.Includes z m₀ ∨ LogOdds f z a p)
    (pos : 0 < fixedVariance (z ∘ f) a y p) (c : ℝ) (hc : 0 ≤ c) :
    let θ := target f a y m₀ p
    let F := effect (z ∘ f) a y
    let W := fixedVariance (z ∘ f) a y
    let V := fullVariance (z ∘ f) a y
    WaldLimits P (fitted U p (fixedAverage (z ∘ f) a y p)) (hcZero U p W)
      θ (Real.sqrt (W p)) c ∧
    WaldLimits P (fitted U p F) (hcZero U p V) θ (Real.sqrt (V p)) c ∧
    HCZeroCoverage P U p F W θ (V p) c := by
  intro θ F W V
  have sm := h.smoothEffect y
  have cw := (h.smoothFixed y).continuousAt
  have eq : V p = deltaVariance F p := (h.varianceEq y).eq_of_nhds
  have cv : ContinuousAt V p := (deltaContinuous sm).congr (h.varianceEq y).symm
  have vp : 0 < V p := add_pos_of_pos_of_nonneg pos (Finset.sum_nonneg
    (fun i _ => mul_nonneg (h.positive i).le (sq_nonneg _)))
  have tar : θ = F p := (h.identify means correct).symm
  rw [tar]
  refine ⟨sample.hcWald hp (h.smoothFixedAverage y) cw (h.fixedDelta y) pos c hc,
    sample.hcWald hp sm cv eq vp c hc,?_⟩
  rw [eq]
  exact sample.hcCoverage hp sm cw pos (eq ▸ vp) hc

open ProbabilityTheory

theorem gaussianBand {s t : ℝ} (hs : 0 ≤ s) (st : s < t) :
    gaussianReal 0 1 (Set.Icc (-s) s) < gaussianReal 0 1 (Set.Icc (-t) t) := by
  let μ := gaussianReal 0 1
  have nz : μ (Set.Ioo s t) ≠ 0 := by
    intro hz
    have zero := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hz
    rw [Real.volume_Ioo] at zero
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr st)).ne' zero
  have dis : Disjoint (Set.Icc (-s) s) (Set.Ioo s t) :=
    Set.disjoint_left.mpr fun _ ha hb => (not_lt_of_ge ha.2) hb.1
  have incl : Set.Icc (-s) s ∪ Set.Ioo s t ⊆ Set.Icc (-t) t := by
    rintro u (hu|hu)
    · exact ⟨(neg_le_neg st.le).trans hu.1,hu.2.trans st.le⟩
    · exact ⟨by linarith [hu.1],hu.2.le⟩
  apply lt_of_lt_of_le _ (measure_mono (μ := μ) incl)
  rw [← ENNReal.toReal_lt_toReal (measure_ne_top μ _) (measure_ne_top μ _),
    measure_union dis measurableSet_Ioo,ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  exact lt_add_of_pos_right _ (ENNReal.toReal_pos nz (measure_ne_top μ _))

omit [LinearOrder I] in
theorem Model.mixZero (h : Model x a p) (y : I → ℝ) :
    mixVariance x a y p = 0 ↔
      ∀ i, a i = 1 → gap x a y (tilt x a) p i = effect x a y p := by
  rw [mixVariance,Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (h.positive i).le (sq_nonneg _))]
  constructor
  · intro zero i hi
    have eq := zero i (Finset.mem_univ _)
    simpa [mixIF,composition,hi,(h.positive i).ne',h.mass.ne',sub_eq_zero] using eq
  · intro same i _
    rcases h.binary i with hi|hi
    · simp [mixIF,composition,hi]
    · simp [mixIF,composition,same i hi]

omit [LinearOrder I] in
/-- With heterogeneous fitted contrasts among treated profiles, using
the fixed-row sandwich for the population ATT strictly undercovers. -/
theorem Model.shortfall (h : Model x a p) (pos : 0 < fixedVariance x a y p)
    (different : ∃ i, a i = 1 ∧ gap x a y (tilt x a) p i ≠ effect x a y p)
    {c : ℝ} (hc : 0 < c) :
    let d := c * (Real.sqrt (fixedVariance x a y p) / Real.sqrt (fullVariance x a y p))
    gaussianReal 0 1 (Set.Icc (-d) d) < gaussianReal 0 1 (Set.Icc (-c) c) := by
  have nz : mixVariance x a y p ≠ 0 := by
    obtain ⟨i,hi,ne⟩ := different
    exact fun zero => ne ((h.mixZero y).mp zero i hi)
  have mp : 0 < mixVariance x a y p := lt_of_le_of_ne
    (Finset.sum_nonneg (fun i _ => mul_nonneg (h.positive i).le (sq_nonneg _))) nz.symm
  have lt : fixedVariance x a y p < fullVariance x a y p := lt_add_of_pos_right _ mp
  apply gaussianBand (by positivity)
  exact mul_lt_of_lt_one_right hc ((div_lt_one (Real.sqrt_pos.mpr (pos.trans lt))).mpr
    (Real.sqrt_lt_sqrt pos.le lt))

end
end CausalEconometrics.Entropy
