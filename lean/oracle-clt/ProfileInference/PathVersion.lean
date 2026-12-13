import ProfileInference.PathError

/-! The version of the tilted control regression has no bearing on
the target, even when it is integrated over both treatment arms. -/
open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ} {H : Population X μ δ}
  {w s : Z → ℝ} {g : X → ℝ}
variable [IsProbabilityMeasure μ]

theorem Regression.unique {f : X → ℝ} (r : Regression H w g) (q : Regression H w f)
    (tw : Test w) (pw : ∀ z, 0 < w z) : g ∘ H.x =ᵐ[μ] f ∘ H.x := by
  let b := fun u => g u - f u
  let d := fun u => b u * b u
  have tb : Test b := r.test.sub q.test
  have td : Test d := tb.mul tb
  have dx := td.comp H.mx
  have nn (u) : 0 ≤ d u := mul_self_nonneg _
  have int {m : X → ℝ} (tm : Test m) := (tw.mul (((controlTest H).mul
    ((outcomeTest H).sub (tm.comp H.mx))).mul (tb.comp H.mx))).int (ν := μ)
  have iz := (tw.mul ((controlTest H).mul dx)).int (ν := μ)
  have zero : ∫ z, w z*((1-H.a z)*d (H.x z)) ∂μ = 0 := by
    have e := congrArg₂ (· - ·) (q.eq b tb) (r.eq b tb)
    rw [sub_zero,← integral_sub (int q.test) (int r.test)] at e
    refine Eq.trans ?_ e
    apply integral_congr_ae
    filter_upwards with z
    unfold d b
    ring
  have nz (z) := sub_nonneg.mpr (H.unitTreatment z).2
  have az := (integral_eq_zero_iff_of_nonneg
    (fun z => mul_nonneg (pw z).le (mul_nonneg (nz z) (nn (H.x z)))) iz).mp zero
  have eq : (∫ z, (1-H.p (H.x z))*d (H.x z) ∂μ) = 0 := by
    refine Eq.trans ?_ (H.treatment d td.meas dx.int)
    apply integral_congr_ae
    filter_upwards [az] with z hz
    have h := (mul_eq_zero.mp hz).resolve_left (pw z).ne'
    linarith only [h]
  have pos (z) := H.pos.trans_le (H.overlap (H.x z))
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun z => mul_nonneg (pos z).le (nn (H.x z)))
    (((testConst 1).sub ((pTest H).comp H.mx)).mul dx).int).mp eq
  filter_upwards [ae] with z hz
  have h : d (H.x z) = 0 := (mul_eq_zero.mp hz).resolve_left (pos z).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).elim id id)

end
end CausalEconometrics.Efficiency
