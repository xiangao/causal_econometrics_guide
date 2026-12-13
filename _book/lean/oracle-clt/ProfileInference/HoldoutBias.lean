import ProfileInference.HoldoutArm

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Holdout
open ATT Influence BLP.OOB
noncomputable section
variable {Z Ω X : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {x : Z → X} {d y : Z → ℝ}

namespace Arm
variable (A : Arm μ x d y) (F : Fit μ x) (b : Column X)

omit [IsProbabilityMeasure μ] in
theorem decomposition (z : Z) :
    b.x (x z)*A.score F z - b.x (x z)*A.target F (x z) =
      (b.x (x z)*F.w (x z))*(d z*(y z-A.m (x z))) +
      (b.x (x z)*F.w (x z)*(A.m (x z)-F.f (x z)))*(d z-A.p (x z)) := by
  unfold score target bias
  ring

/-- The identity holds for every bounded profile weight. Incorrect
regression and weighting change the target by their product. -/
theorem weightedMean :
    (∫ z, b.x (x z)*A.score F z ∂μ) = ∫ z, b.x (x z)*A.target F (x z) ∂μ := by
  let g u := b.x u * F.w u
  let h u := g u * (A.m u-F.f u)
  obtain ⟨C,hc⟩ := F.bound
  have mg : Measurable g := b.mx.mul F.mw
  have mh : Measurable h := mg.mul (A.mm.sub F.mf)
  have bound u : |g u| ≤ C := by
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (b.unit u)).trans (hc u)
  have lg : MemLp (g ∘ x) 2 μ :=
    MemLp.of_bound (mg.comp A.mx).aestronglyMeasurable C
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact bound (x z))
  have lh : MemLp (h ∘ x) 2 μ :=
    boundedMul (mg.comp A.mx) (fun z => bound (x z)) (A.mean.sub F.lp)
  have lr : MemLp (fun z => d z*(y z-A.m (x z))) 2 μ :=
    boundedMul A.md A.dUnit (A.outcome.sub A.mean)
  have la : MemLp (fun z => d z-A.p (x z)) 2 μ := by
    apply MemLp.of_bound (A.md.sub (A.mp.comp A.mx)).aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs]
    apply ATT.probabilityGap _ (A.prob _)
    rcases A.binary z with e|e <;> simp [e]
  have l := (weightedLp b (A.square F) A.mx).integrable (by norm_num)
  have r := (weightedLp b (A.targetLp F) A.mx).integrable (by norm_num)
  apply sub_eq_zero.mp
  erw [← integral_sub l r]
  change (∫ z, b.x (x z)*A.score F z - b.x (x z)*A.target F (x z) ∂μ) = 0
  simp_rw [A.decomposition F b]
  erw [integral_add (lg.integrable_mul lr) (lh.integrable_mul la),
    A.residual g mg lg,A.assign h mh lh,add_zero]

theorem unbiased (ok : A.Correct F) :
    (∫ z, b.x (x z)*A.score F z ∂μ) = ∫ z, b.x (x z)*A.m (x z) ∂μ := by
  rw [A.weightedMean F b,A.exactTarget F ok]

end Arm

end
end CausalEconometrics.Holdout
