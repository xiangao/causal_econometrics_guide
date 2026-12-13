import ProfileInference.RegularCoverage

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section
variable {I Ω : Type*} [Fintype I]

/-- The set of all potential frequency vectors is countable, irrespective
of the sampling probabilities and the sample size. -/
def rationalRows (I : Type*) := Set.range (fun q : I → ℚ => fun i => (q i : ℝ))

variable {F G : (I → ℝ) → ℝ} {p : I → ℝ}

theorem measurableVersion (h : ContDiffAt ℝ 1 F p) :
    ∃ H : (I → ℝ) → ℝ, Measurable H ∧ H =ᶠ[𝓝 p] F ∧ ∀ q ∈ rationalRows I, H q = F q := by
  classical
  obtain ⟨s,hs,os,ps⟩ := mem_nhds_iff.mp (h.eventually (by simp))
  have ct : ContinuousOn F s := fun x hx => (show ContDiffAt ℝ 1 F x from hs hx).continuousAt.continuousWithinAt
  let f := s.piecewise F (fun _ => 0)
  have m : Measurable f := ct.measurable_piecewise continuousOn_const os.measurableSet
  let H := (rationalRows I).piecewise F f
  refine ⟨H,?_,?_,fun q hq => piecewise_eq_of_mem _ _ _ hq⟩
  · apply measurable_of_measurable_on_compl_countable (rationalRows I) (countable_range _)
    have eq : (rationalRows I)ᶜ.domRestrict H = f ∘ Subtype.val := by
      funext q
      exact piecewise_eq_of_notMem _ _ _ q.property
    rw [eq]
    exact m.comp measurable_subtype_coe
  · filter_upwards [os.mem_nhds ps] with q hq
    simp [H,f,piecewise,hq]

variable [LinearOrder I] [LocallyFiniteOrderBot I]

omit [Fintype I] in
theorem tableRational (U : ℕ → Ω → ℝ) (p : I → ℝ) (n : ℕ) (ω : Ω) :
    table U p n ω ∈ rationalRows I := by
  refine ⟨fun i => (n:ℚ)⁻¹ * ∑ j ∈ Finset.range n,
    if start p i ≤ U j ω ∧ U j ω < start p i + p i then 1 else 0,?_⟩
  funext i
  simp [table,mean,Pi.smul_apply,Finset.sum_apply,category]

variable [MeasurableSpace Ω] {U : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

theorem localConsistency (h : UniformSeeds P U) (hp : Weights p) (df : ContDiffAt ℝ 1 F p) :
    Consistent P (kernel P U p F)
      (gaussianReal 0 (spread P U (category p) (fderiv ℝ F p))) := by
  obtain ⟨H,mH,eq,same⟩ := measurableVersion df
  have k : kernel P U p F = kernel P U p H := by
    funext n ω
    unfold kernel
    congr 1
    funext z
    rw [refit,refit,same _ (tableRational _ _ _ _),same _ (tableRational _ _ _ _)]
  rw [k]
  exact h.consistent hp mH ((df.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq eq.symm)

omit [MeasurableSpace Ω] [Fintype I] in
theorem sameSamples {B : ℕ} (U : ℕ → Ω → ℝ) (p : I → ℝ)
    (same : ∀ q ∈ rationalRows I, F q = G q) :
    samples B U p F = samples B U p G := by
  funext n z i
  exact same _ (tableRational _ _ _ _)

theorem localCoverage (h : UniformSeeds P U) (hp : Weights p)
    (df : ContDiffAt ℝ 1 F p) (dg : ContDiffAt ℝ 1 G p)
    (vf : spread P U (category p) (fderiv ℝ F p) ≠ 0)
    (vg : spread P U (category p) (fderiv ℝ G p) ≠ 0) :
    Guarantees P U p F G := by
  obtain ⟨H,mH,eq,same⟩ := measurableVersion df
  obtain ⟨K,mK,ek,also⟩ := measurableVersion dg
  have cov := smoothCoverage h hp mH mK
    ((df.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq eq.symm)
    ((dg.hasStrictFDerivAt_fderiv one_ne_zero).congr_of_eventuallyEq ek.symm) vf vg
  unfold Guarantees at cov ⊢
  rw [sameSamples U p same,sameSamples U p also,eq.eq_of_nhds,ek.eq_of_nhds] at cov
  exact cov

end
end CausalEconometrics.Bootstrap
