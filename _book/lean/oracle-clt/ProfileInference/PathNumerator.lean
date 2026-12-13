import ProfileInference.PathError

/-! The change of the imputed residual has linear term E[s oracle]
and a remainder bounded by t² times a constant independent of the fit. -/
open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ} {H : Population X μ δ}
  {w s : Z → ℝ} {g : X → ℝ}

def num (H : Population X μ δ) (w : Z → ℝ) :=
  ∫ z, w z * (H.y z - fit H w (H.x z)) ∂μ

def errorWeight (H : Population X μ δ) (g : X → ℝ) (u : X) :=
  (H.m u - g u) * inv H u

def extra (H : Population X μ δ) (g : X → ℝ) (z : Z) :=
  (H.a z-H.p (H.x z))*errorWeight H g (H.x z)

theorem weightTest (H : Population X μ δ) (tg : Test g) : Test (errorWeight H g) :=
  ((mTest H).sub tg).mul (invTest H)

theorem extraTest (H : Population X μ δ) (tg : Test g) : Test (extra H g) :=
  ((armTest H).sub ((pTest H).comp H.mx)).mul ((weightTest H tg).comp H.mx)

theorem oracleTest (H : Population X μ δ) : Test H.oracle := by
  have eq : H.oracle = fun z => (H.a z-H.p (H.x z)) *
      ((H.y z-H.m (H.x z))*inv H (H.x z)) := by
    funext z
    have pos := H.pos.trans_le (H.overlap (H.x z))
    unfold Population.oracle numerator inv
    field_simp
    ring
  rw [eq]
  exact ((armTest H).sub ((pTest H).comp H.mx)).mul
    (((outcomeTest H).sub ((mTest H).comp H.mx)).mul ((invTest H).comp H.mx))

variable [IsProbabilityMeasure μ]

theorem numTreated (H : Population X μ δ) (tw : Test w) (nw : ∀ z, 0 < w z) :
    num H w = ∫ z, w z * (H.a z * (H.y z-fit H w (H.x z))) ∂μ := by
  have r := fitSpec H tw nw
  have h := r.eq _ (testConst 1)
  have test := (outcomeTest H).sub (r.test.comp H.mx)
  unfold num
  rw [← sub_eq_zero, ← integral_sub (tw.mul test).int (tw.mul ((armTest H).mul test)).int]
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  ring

theorem numSplit (H : Population X μ δ) (tw : Test w) (nw : ∀ z, 0 < w z) :
    num H w = (∫ z, w z * H.oracle z ∂μ) + ∫ z, w z * extra H (fit H w) z ∂μ := by
  have r := fitSpec H tw nw
  have h := r.eq _ (invTest H)
  have test := (outcomeTest H).sub (r.test.comp H.mx)
  rw [← integral_add (tw.mul (oracleTest H)).int (tw.mul (extraTest H r.test)).int,
    ← sub_eq_zero]
  unfold num
  erw [← integral_sub (tw.mul test).int
    ((tw.mul (oracleTest H)).int.add (tw.mul (extraTest H r.test)).int)]
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.add_apply]
  have pos := H.pos.trans_le (H.overlap (H.x z))
  unfold Population.oracle numerator extra errorWeight inv
  field_simp
  ring

theorem expansion (H : Population X μ δ) (ts : Test s) {t : ℝ} (nw : ∀ z, 0 < tilt s t z) :
    num H (tilt s t) = (∫ z, H.oracle z ∂μ) + t*(∫ z, s z*H.oracle z ∂μ)
      + t*(∫ z, s z*extra H (fit H (tilt s t)) z ∂μ) := by
  have r := fitSpec H (ts.tilted t) nw
  have tb := weightTest H r.test
  have e : (∫ z, extra H (fit H (tilt s t)) z ∂μ) = 0 :=
    H.treatment _ tb.meas (tb.comp H.mx).int
  rw [numSplit H (ts.tilted t) nw,tiltMoment ts (oracleTest H),
    tiltMoment ts (extraTest H r.test),e,zero_add]

theorem base (H : Population X μ δ) : num H (fun _ => 1) = ∫ z, H.oracle z ∂μ := by
  simpa [show tilt (fun _ : Z => 0) 0 = fun _ => 1 by ext; simp [tilt]] using expansion H (testConst 0) (t := 0) (by simp [tilt])

theorem remainder {t M : ℝ} (r : Regression H (tilt s t) g) (ts : Test s)
    (p : 0 < M) (b : ∀ z, |s z| ≤ M) :
    |∫ z, s z * extra H g z ∂μ| ≤ M*δ⁻¹*(|t| * (M*δ⁻¹)) := by
  have pos := H.pos
  have i := (((mTest H).sub r.test).abs.comp H.mx).int (ν := μ)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i.const_mul (M*δ⁻¹)) ?_).trans ?_
  · filter_upwards with z
    simp only [Real.norm_eq_abs,extra,errorWeight,inv,abs_mul]
    have l := probabilityGap (H.unitTreatment z) (H.prob (H.x z))
    have v : |(1-H.p (H.x z))⁻¹| ≤ δ⁻¹ := by
      rw [abs_of_pos (inv_pos.mpr (pos.trans_le (H.overlap _)))]
      exact inv_anti₀ pos (H.overlap _)
    calc
      _ ≤ M * (1 * (|H.m (H.x z)-g (H.x z)| * δ⁻¹)) :=
        mul_le_mul (b z) (mul_le_mul l (mul_le_mul_of_nonneg_left v (abs_nonneg _))
          (by positivity) zero_le_one) (by positivity) p.le
      _ = _ := by ring
  · rw [integral_const_mul]
    simp_rw [abs_sub_comm (H.m _) (g _)]
    exact mul_le_mul_of_nonneg_left (r.stability ts p b) (by positivity)

theorem numDerivative (H : Population X μ δ) (ts : Test s) :
    HasDerivAt (fun t => num H (tilt s t)) (∫ z, s z * H.oracle z ∂μ) 0 := by
  obtain ⟨M,p,b⟩ := ts.bound
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  have lim : Tendsto (fun t : ℝ => M*δ⁻¹*(|t| * (M*δ⁻¹))) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).abs.mul_const (M*δ⁻¹)
      |>.const_mul (M*δ⁻¹)
  filter_upwards [ts.positive,lim.eventually_lt_const hc] with t ht h
  have bd := remainder (fitSpec H (ts.tilted t) ht) ts p b
  simp only [zero_add,expansion H ts ht,show tilt s 0 = fun _ => 1 by ext; simp [tilt],
    base,smul_eq_mul,Real.norm_eq_abs]
  rw [show ∀ a b c : ℝ, a+b+c-a-b = c by intros; ring,abs_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (bd.trans h.le) (abs_nonneg _)

end
end CausalEconometrics.Efficiency
