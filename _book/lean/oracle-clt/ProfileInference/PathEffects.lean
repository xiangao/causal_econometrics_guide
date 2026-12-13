import ProfileInference.PathNumerator
import ProfileInference.PathInformation

/-! Derivatives of the standardized arm means, ATE, ATT and the
paired ATT minus ATE. All take the same observed-law density as input. -/
open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ} {H : Population X μ δ}
  {w s : Z → ℝ} {g : X → ℝ}
variable [IsProbabilityMeasure μ]

def arm (H : Population X μ δ) (w : Z → ℝ) :=
  ∫ z, w z * fit H w (H.x z) ∂μ

def ate (J : Treated H) (w : Z → ℝ) := arm J.reverse w - arm H w

def att (H : Population X μ δ) (w : Z → ℝ) :=
  num H w / (∫ z, w z * H.a z ∂μ)

theorem armIdentity (H : Population X μ δ) (tw : Test w) (nw : ∀ z, 0 < w z) :
    arm H w = (∫ z, w z*H.y z ∂μ) - num H w := by
  have r := fitSpec H tw nw
  unfold arm num
  simp_rw [mul_sub]
  rw [integral_sub (tw.mul (outcomeTest H)).int (tw.mul (r.test.comp H.mx)).int]
  ring

theorem armBase (H : Population X μ δ) :
    arm H (fun _ => 1) = ∫ z, H.m (H.x z) ∂μ := by
  rw [armIdentity H (testConst 1) (fun _ => zero_lt_one),base,H.imputationMean]
  simp

theorem ateBase (J : Treated H) : ate J (fun _ => 1) = J.ate := by
  erw [ate,armBase,armBase,Treated.ate,integral_sub
    (unitIntegrable (J.mm.comp H.mx) (fun z => J.mean _)) ((mTest H).comp H.mx).int]
  rfl

theorem attBase (H : Population X μ δ) : att H (fun _ => 1) = H.target := by
  rw [att,base,H.oracleMean]
  simp only [one_mul,Population.target,Population.fraction]

theorem expectationDerivative {f : Z → ℝ} (ts : Test s) (tf : Test f) :
    HasDerivAt (fun t => ∫ z, tilt s t z * f z ∂μ) (∫ z, s z*f z ∂μ) 0 := by
  simp_rw [tiltMoment ts tf]
  simpa using (((hasDerivAt_id (0:ℝ)).mul_const (∫ z, s z*f z ∂μ)).const_add
    (∫ z, f z ∂μ))

theorem centeredGradient {T : (Z → ℝ) → ℝ} {f : Z → ℝ} (tf : Test f)
    (rep : Represents μ T f) : Gradient μ T (fun z => f z - ∫ u, f u ∂μ) := by
  refine ⟨tf.centered,fun s hs => ?_⟩
  simp_rw [mul_sub]
  rw [integral_sub (hs.mul tf).int (hs.int.mul_const _), integral_mul_const,
    hs.center,zero_mul,sub_zero]
  exact rep s hs

def armIF (H : Population X μ δ) (z : Z) :=
  H.m (H.x z) + (1-H.a z)*(H.y z-H.m (H.x z))/(1-H.p (H.x z)) -
    ∫ v, H.m (H.x v) ∂μ

theorem armGradient (H : Population X μ δ) : Gradient μ (arm H) (armIF H) := by
  have test := (outcomeTest H).sub (oracleTest H)
  have eq : armIF H = fun z =>
      (H.y z-H.oracle z) - ∫ u, H.y u-H.oracle u ∂μ := by
    funext z
    rw [integral_sub (outcomeTest H).int (oracleTest H).int,H.imputationMean]
    have pos := H.pos.trans_le (H.overlap (H.x z))
    unfold armIF Population.oracle numerator
    field_simp
    ring
  rw [eq]
  apply centeredGradient test
  intro s hs
  simp_rw [mul_sub]
  rw [integral_sub (hs.mul (outcomeTest H)).int (hs.mul (oracleTest H)).int]
  apply ((expectationDerivative hs.toTest (outcomeTest H)).sub
    (numDerivative H hs.toTest)).congr_of_eventuallyEq
  filter_upwards [hs.positive] with t ht
  exact armIdentity H (hs.tilted t) ht

theorem ateArmDifference (J : Treated H) : J.ateIF = fun z => armIF J.reverse z - armIF H z := by
  funext z
  rw [Treated.ateIF,← ateBase J,ate,armBase,armBase]
  unfold armIF Population.oracle
  erw [augmentedDifference _ _ _ _ _ _ (H.pos.trans_le (H.overlap _))
    (J.reverse.pos.trans_le (J.reverse.overlap _))]
  simp only [Treated.reverse,sub_sub_cancel]
  ring

theorem ateGradient (J : Treated H) : Gradient μ (ate J) J.ateIF := by
  rw [ateArmDifference J]
  exact (armGradient J.reverse).sub (armGradient H)

theorem attGradient (H : Population X μ δ) (pos : 0 < H.fraction) :
    Gradient μ (att H) H.attIF := by
  have score := (oracleTest H).sub ((armTest H).mul (testConst H.target))
  refine ⟨⟨score.div _,?_⟩,fun s hs => ?_⟩
  · unfold Population.attIF
    rw [integral_div,H.centeredMean pos,zero_div]
  have e : (∫ z, tilt s 0 z * H.a z ∂μ) = H.fraction := by simp [tilt,Population.fraction]
  have d := (numDerivative H hs.toTest).div
    (expectationDerivative (μ := μ) hs.toTest (armTest H)) (e.symm ▸ pos.ne')
  rw [e,show tilt s 0 = fun _ => 1 by ext; simp [tilt],base,H.oracleMean] at d
  unfold att
  convert d using 1
  simp only [Population.attIF,Population.score, ← mul_div_assoc,mul_sub,← mul_assoc]
  rw [integral_div,integral_sub (hs.mul (oracleTest H)).int
    ((hs.mul (armTest H)).int.mul_const _),integral_mul_const,Population.target]
  field_simp

theorem pairedGradient (J : Treated H) (pos : 0 < H.fraction) :
    Gradient μ (fun w => att H w - ate J w) (fun z => H.attIF z-J.ateIF z) :=
  (attGradient H pos).sub (ateGradient J)

end
end CausalEconometrics.Efficiency
