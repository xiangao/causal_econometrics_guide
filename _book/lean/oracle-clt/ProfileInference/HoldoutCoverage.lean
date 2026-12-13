import ProfileInference.HoldoutTraining

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

omit [IsProbabilityMeasure μ] in
theorem missedTarget (s : Sample P μ U) (g : Z → ℝ) (mg : Measurable g)
    (lp : MemLp g 2 μ) (θ z : ℝ) (miss : (∫ v, g v ∂μ) ≠ θ) :
    Tendsto (fun n => P {t | covers (mean U g n t) (se U g n t) θ z})
      atTop (𝓝 0) := by
  let H := fun i => g ∘ U i
  have law := ((s.law 0).identDistrib HasLaw.id).comp mg
  have l : MemLp (H 0) 2 P := law.memLp_iff.mpr lp
  have ind : Pairwise fun i j => IndepFun (H i) (H j) P :=
    fun _ _ ne => (s.ind.indepFun ne).comp mg mg
  have same (i) : IdentDistrib (H i) (H 0) P P :=
    ((s.law i).identDistrib (s.law 0)).comp mg
  apply biasedIntervalCoverage P (mean U g) (fun n t => z*se U g n t) _ θ miss
  · apply tendstoInMeasure_of_tendsto_ae
    · intro n
      have mu := s.meas
      apply Measurable.aestronglyMeasurable
      unfold mean scoreMean
      fun_prop
    erw [← law.integral_eq]
    exact strong_law_ae_real H (l.integrable (by norm_num)) ind same
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    have mu := s.meas
    apply Measurable.aestronglyMeasurable
    unfold se scoreSE scoreSpread scoreMean
    fun_prop
  filter_upwards [oracleSampleVarianceLimit P H l ind same] with t h
  have lim := (h.sqrt.div_atTop (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop)).const_mul z
  rw [mul_zero] at lim
  exact lim

variable {T : Type*} [MeasurableSpace T] {Q : Measure T} [IsProbabilityMeasure Q]

/-- Evaluate coverage for a specified causal target. Training draws with
a nonzero policy-weighted bias contribute zero, even after a clean split. -/
theorem policyCoverage (A B : T → Rule X) (E : T → Evaluation μ x) (c : ℝ)
    (s : Sample P μ U)
    (joint : Measurable (fun u : T × Z => gain (A u.1) (B u.1) (E u.1) c u.2))
    (θ : T → ℝ) (mt : Measurable θ) (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n => (Q.prod P) (event (fun t => mean U (gain (A t) (B t) (E t) c))
      (fun t => se U (gain (A t) (B t) (E t) c)) θ z n)) atTop
      (𝓝 (∫⁻ t, if value (A t) (B t) (E t) c = θ t then
        (if Var[gain (A t) (B t) (E t) c; μ] = 0 then 1 else level z) else 0 ∂Q)) := by
  apply integrateCoverage
  · intro n
    have m (i) : Measurable fun u : T × Ω => gain (A u.1) (B u.1) (E u.1) c (U i u.2) :=
      joint.comp (measurable_fst.prodMk ((s.meas i).comp measurable_snd))
    apply measurableEvent _ _ _ _ mt
    · unfold mean scoreMean
      fun_prop
    unfold se scoreSE scoreSpread scoreMean
    fun_prop
  filter_upwards with t
  have mg := gainMeas (A t) (B t) (E t) c
  have lp := gainLp (A t) (B t) (E t) c
  split
  · rename_i h
    have good := conditionalCoverage s _ mg lp z hz
    rw [gainMean,h] at good
    exact good
  rename_i h
  exact missedTarget s _ mg lp (θ t) z (by rw [gainMean]; exact h)

end
end CausalEconometrics.Holdout
