import ProfileInference.PathMean

/-! Test the conditional mean equation with the sign of the regression
change divided by the control probability. This yields an L¹ bound with
no differentiation under a conditional expectation. -/
open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ} {H : Population X μ δ}
  {w s : Z → ℝ} {g : X → ℝ}

def inv (H : Population X μ δ) (u : X) := (1-H.p u)⁻¹

theorem invTest (H : Population X μ δ) : Test (inv H) := by
  have pos := H.pos
  refine ⟨(measurable_const.sub H.mp).inv,δ⁻¹,by positivity,fun u => ?_⟩
  rw [inv,abs_of_pos (inv_pos.mpr (pos.trans_le (H.overlap _)))]
  exact inv_anti₀ pos (H.overlap u)

theorem pTest (H : Population X μ δ) : Test H.p := testUnit H.mp H.prob

theorem mTest (H : Population X μ δ) : Test H.m := testUnit H.mm H.mean

theorem Regression.test (r : Regression H w g) : Test g := testUnit r.meas r.unit

def signTest (H : Population X μ δ) (g : X → ℝ) (u : X) :=
  if g u ≥ H.m u then 1 else (-1:ℝ)

theorem signBound (H : Population X μ δ) (g : X → ℝ) (u : X) : |signTest H g u| = 1 := by
  unfold signTest
  split <;> norm_num

theorem signIdentity (H : Population X μ δ) (g : X → ℝ) (u : X) :
    (g u - H.m u)*signTest H g u = |g u - H.m u| := by
  unfold signTest
  split
  · rename_i h; rw [abs_of_nonneg (sub_nonneg.mpr h),mul_one]
  · rename_i h; rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring

theorem signMeas (H : Population X μ δ) (tg : Test g) : Test (signTest H g) :=
  ⟨Measurable.ite (measurableSet_le H.mm tg.meas) measurable_const measurable_const,
    1,zero_lt_one,fun u => (signBound H g u).le⟩

theorem Test.abs {f : Z → ℝ} (h : Test f) : Test (fun z => |f z|) := by
  obtain ⟨M,p,b⟩ := h.bound
  exact ⟨continuous_abs.measurable.comp h.meas,M,p,fun z => by simpa using b z⟩

variable [IsProbabilityMeasure μ]

theorem signedMoment (H : Population X μ δ) (tg : Test g) :
    (∫ z, (1-H.a z)*(H.y z-g (H.x z))*(signTest H g (H.x z)*inv H (H.x z)) ∂μ) =
      -(∫ z, |g (H.x z)-H.m (H.x z)| ∂μ) := by
  let d := fun z => -|g (H.x z)-H.m (H.x z)|
  let b := fun u => signTest H g u*inv H u
  let c := fun u => (g u-H.m u)*b u
  have tb : Test b := (signMeas H tg).mul (invTest H)
  have tc : Test c := (tg.sub (mTest H)).mul tb
  have idd : Integrable d μ := (((tg.sub (mTest H)).abs.comp H.mx).int).neg
  have base := (H.testTerms d c b tc.meas tb.meas idd (tc.comp H.mx).int (tb.comp H.mx).int).2
  rw [← integral_neg]
  refine Eq.trans ?_ base
  apply integral_congr_ae
  filter_upwards with z
  dsimp [d,c,b,inv]
  rw [← signIdentity]
  have pos := H.pos.trans_le (H.overlap (H.x z))
  field_simp
  ring

theorem Regression.stability {t M : ℝ} (r : Regression H (tilt s t) g)
    (ts : Test s) (p : 0 < M) (b : ∀ z, |s z| ≤ M) :
    (∫ z, |g (H.x z)-H.m (H.x z)| ∂μ) ≤ |t| * (M*δ⁻¹) := by
  let v := fun u => signTest H g u * inv H u
  let f := fun z => (1-H.a z)*(H.y z-g (H.x z))*v (H.x z)
  have tv : Test v := (signMeas H r.test).mul (invTest H)
  have tf : Test f := ((controlTest H).mul ((outcomeTest H).sub
    (r.test.comp H.mx))).mul (tv.comp H.mx)
  have e := r.eq v tv
  rw [tiltMoment ts tf,signedMoment H r.test] at e
  have bd : |∫ z, s z * f z ∂μ| ≤ M * δ⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (M*δ⁻¹)) ?_).trans (by simp)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul (b z) _ (abs_nonneg _) p.le
    simp only [f,v,inv,abs_mul,signBound,one_mul]
    have l := probabilityGap (H.unit z) (r.unit (H.x z))
    have c : |1-H.a z| ≤ 1 := probabilityGap ⟨zero_le_one,le_rfl⟩ (H.unitTreatment z)
    have lc := (mul_le_of_le_one_left (abs_nonneg _) c).trans l
    apply (mul_le_of_le_one_left (abs_nonneg _) lc).trans
    rw [abs_of_pos (inv_pos.mpr (H.pos.trans_le (H.overlap _)))]
    exact inv_anti₀ H.pos (H.overlap _)
  have eq : (∫ z, |g (H.x z)-H.m (H.x z)| ∂μ) = t * ∫ z, s z*f z ∂μ := by
    linarith only [e]
  rw [eq]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left bd (abs_nonneg _)

end
end CausalEconometrics.Efficiency
