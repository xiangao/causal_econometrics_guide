import ProfileInference.HoldoutPolicy

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

def level (z : ℝ) := gaussianReal 0 1 (Set.Icc (-z) z)

def covers (a b θ z : ℝ) := θ ∈ Set.Icc (a-z*b) (a+z*b)

omit [IsProbabilityMeasure μ] in
theorem constantRows (s : Sample P μ U) (g : Z → ℝ) (mg : Measurable g)
    (lp : MemLp g 2 μ) (zero : Var[g; μ] = 0) :
    ∀ᵐ t ∂P, ∀ i, g (U i t) = ∫ v, g v ∂μ := by
  rw [ae_all_iff]
  intro i
  have law := ((s.law i).identDistrib HasLaw.id).comp mg
  have h := ae_eq_integral_of_variance_eq_zero (law.memLp_iff.mpr lp)
    (law.variance_eq.trans zero)
  rwa [law.integral_eq] at h

omit [IsProbabilityMeasure μ] in
theorem constantCoverage (s : Sample P μ U) (g : Z → ℝ) (mg : Measurable g)
    (lp : MemLp g 2 μ) (zero : Var[g; μ] = 0) (z : ℝ) (n : ℕ) (hn : 0 < n) :
    P {t | covers (mean U g n t) (se U g n t) (∫ v, g v ∂μ) z} = 1 := by
  refine (measure_congr (t := Set.univ) ?_).trans measure_univ
  filter_upwards [constantRows s g mg lp zero] with t h
  have nn : (n:ℝ) ≠ 0 := by positivity
  simp [covers,mean,se,scoreSE,scoreSpread,scoreMean,h,nn]

omit [IsProbabilityMeasure μ] in
/-- Zero-variance training draws contribute one to coverage, even
though the studentized limit theorem requires strictly positive variance. -/
theorem conditionalCoverage (s : Sample P μ U) (g : Z → ℝ) (mg : Measurable g)
    (lp : MemLp g 2 μ) (z : ℝ) (hz : 0 ≤ z) :
    Tendsto (fun n => P {t | covers (mean U g n t) (se U g n t) (∫ v, g v ∂μ) z})
      atTop (𝓝 (if Var[g; μ] = 0 then 1 else level z)) := by
  split
  · rename_i h
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn =>
      (constantCoverage s g mg lp h z n hn).symm)
  rename_i h
  exact (meanWald s g mg lp (lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm h)) z hz).2.2

end
end CausalEconometrics.Holdout
