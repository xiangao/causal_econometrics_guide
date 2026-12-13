import ProfileInference.RowStudy
import ProfileInference.FiveHundred

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

variable {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → S}
    {R : ℕ → ℕ → Ω → ℕ} {v : S → I → ℝ}
    {F : (I → ℝ) → ℝ} {D : (I → ℝ) →L[ℝ] ℝ}

def refits (B : ℕ) (R : ℕ → ℕ → Ω → ℕ) (U : ℕ → Ω → S)
    (v : S → I → ℝ) (F : (I → ℝ) → ℝ) (n : ℕ) (z : Ω × (Fin B → Ω)) (i : Fin B) :=
  F (resample R U v z.1 n (z.2 i))

omit [MeasurableSpace S] [Fintype I] in
theorem reverseSpread (P : Measure Ω) (U : ℕ → Ω → S) (v : S → I → ℝ)
    (D : (I → ℝ) →L[ℝ] ℝ) : spread P U v (-D) = spread P U v D :=
  congrArg Real.toNNReal (variance_neg (μ := P) (X := fun w => D (v (U 0 w))))

theorem Study.experiment (h : Study P U v) (r : Indices P R) (B : ℕ) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (target P U v)) :
    BootstrapLaw (repeated P B) (gaussianReal 0 (spread P U v D)) root (F (target P U v))
      (fun n z => F (mean U v n z.1)) (refits B R U v F) := by
  let T := fun n w => root n * (F (target P U v) - F (mean U v n w))
  let A := fun n w z => root n * (F (resample R U v w n z) - F (mean U v n w))
  have mt (n) : Measurable (T n) :=
    measurable_const.mul (measurable_const.sub (mf.comp (h.toSeeds.meanMeas h.feature n)))
  have ma (n) : Measurable (Function.uncurry (A n)) :=
    measurable_const.mul ((mf.comp (h.resampleMeas r n)).sub
      ((mf.comp (h.toSeeds.meanMeas h.feature n)).comp measurable_fst))
  have law := h.delta mf.neg df.neg
  simp only [Pi.neg_apply,neg_sub_neg,reverseSpread] at law
  exact repeatedLimit B mt ma law (h.conditional r mf df)

/-- Fixed B, with no limit in the number of resamples. -/
theorem Study.percentiles (h : Study P U v) (r : Indices P R) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (target P U v)) (pos : spread P U v D ≠ 0) :
    Intervals500 (repeated P 500) (F (target P U v)) (refits 500 R U v F)
      (gaussianReal 0 (spread P U v D)) := by
  have lo := h.experiment r 500 mf df
  have hi := h.experiment r 500 mf.neg df.neg
  rw [reverseSpread] at hi
  have := nullSingletonClass_gaussianReal (μ := 0) pos
  apply point500 lo hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    unfold root
    positivity
  · intro n
    apply Measurable.of_eval
    intro i
    exact (mf.comp (h.resampleMeas r n)).comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))

end
end CausalEconometrics.FrontDoor
