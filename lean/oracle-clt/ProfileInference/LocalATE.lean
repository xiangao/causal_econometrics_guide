import ProfileInference.PathEffects

/-! Along its own influence direction the ATE has exactly zero
remainder. The direction preserves the treatment propensity. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ} {H : Population X μ δ}
  {w s : Z → ℝ} {g : X → ℝ}
variable [IsProbabilityMeasure μ]

def Balanced (H : Population X μ δ) (s : Z → ℝ) :=
  ∀ b : X → ℝ, Test b → ∫ z, s z*((H.a z-H.p (H.x z))*b (H.x z)) ∂μ = 0

theorem armBalanced (H : Population X μ δ) : Balanced H (armIF H) := by
  intro b tb
  let c := ∫ z, H.m (H.x z) ∂μ
  let u := fun x => (H.m x-c)*b x
  let v := fun x => -1*H.p x*inv H x*b x
  have tu : Test u := ((mTest H).sub (testConst c)).mul tb
  have tv : Test v := (((testConst (-1)).mul (pTest H)).mul (invTest H)).mul tb
  have e := (H.testTerms (fun _ => 0) u v tu.meas tv.meas (integrable_const _)
    (tu.comp H.mx).int (tv.comp H.mx).int).2
  rw [integral_zero] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with z
  have pos := H.pos.trans_le (H.overlap (H.x z))
  dsimp only [armIF,u,v,c,inv]
  rcases H.binary z with h|h <;> rw [h] <;> field_simp <;> ring

omit [IsProbabilityMeasure μ] in
theorem reverseBalanced (J : Treated H) : Balanced J.reverse s ↔ Balanced H s := by
  have e (z) : J.reverse.a z-J.reverse.p (H.x z) = -(H.a z-H.p (H.x z)) := by
    simp only [Treated.reverse]; ring
  unfold Balanced
  change (∀ b : X → ℝ, Test b → ∫ z, s z*((J.reverse.a z-J.reverse.p (H.x z))*b (H.x z)) ∂μ = 0) ↔ _
  simp only [e,neg_mul,mul_neg,integral_neg,neg_eq_zero]

theorem ateBalanced (J : Treated H) : Balanced H J.ateIF := by
  intro b tb
  have t := ((armTest H).sub ((pTest H).comp H.mx)).mul (tb.comp H.mx)
  rw [ateArmDifference J]
  simp_rw [sub_mul (armIF J.reverse _) (armIF H _)]
  erw [integral_sub ((armGradient J.reverse).mul t).int ((armGradient H).mul t).int,
    (reverseBalanced J).mp (armBalanced J.reverse) b tb,armBalanced H b tb,sub_zero]

theorem Balanced.linear (bal : Balanced H s) (ts : Test s) {t : ℝ}
    (pos : ∀ z, 0 < tilt s t z) :
    num H (tilt s t) = (∫ z, H.oracle z ∂μ) + t*(∫ z, s z*H.oracle z ∂μ) := by
  have r := fitSpec H (ts.tilted t) pos
  rw [expansion H ts pos]
  have e : ∫ z, s z*extra H (fit H (tilt s t)) z ∂μ = 0 :=
    bal _ (weightTest H r.test)
  rw [e,mul_zero,add_zero]

theorem exactATE (J : Treated H) {t : ℝ} (pos : ∀ z, 0 < tilt J.ateIF t z) :
    ate J (tilt J.ateIF t) = J.ate + t*Var[J.ateIF; μ] := by
  have h := ateGradient J
  have bal := ateBalanced J
  have rev := (reverseBalanced J).mpr bal
  have e : Var[J.ateIF; μ] =
      (∫ z, J.ateIF z*H.oracle z ∂μ) - ∫ z, J.ateIF z*J.reverse.oracle z ∂μ := by
    have eq (z) : J.ateIF z^2 =
        J.ateIF z*H.oracle z-J.ateIF z*J.reverse.oracle z-J.ateIF z*J.ate := by
      unfold Treated.ateIF; ring
    rw [h.toScore.variance]
    simp_rw [eq]
    have i := (h.mul (oracleTest H)).int (ν := μ)
    have j := (h.mul (oracleTest J.reverse)).int (ν := μ)
    erw [integral_sub (i.sub j) (h.int.mul_const _),integral_sub i j,integral_mul_const,h.center]
    ring
  have y : J.reverse.y = H.y := rfl
  rw [ate,armIdentity _ (h.tilted t) pos,armIdentity _ (h.tilted t) pos,
    bal.linear h.toTest pos,rev.linear h.toTest pos,y,e]
  linarith only [J.ateIdentity]

end
end CausalEconometrics.Efficiency
