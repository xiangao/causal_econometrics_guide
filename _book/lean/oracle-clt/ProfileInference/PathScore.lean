import ProfileInference.JointEffects

/-! Chapter 8. Bounded measurable test functions and local paths of
probability laws with density 1 + t s relative to the observed law. -/
open MeasureTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
noncomputable section

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  {μ : Measure Z} {f g s : Z → ℝ}

structure Test (f : Z → ℝ) : Prop where
  meas : Measurable f
  bound : ∃ M : ℝ, 0 < M ∧ ∀ z, |f z| ≤ M

theorem testConst (c : ℝ) : Test (fun _ : Z => c) :=
  ⟨measurable_const, |c|+1, by positivity, fun _ => by linarith⟩

theorem testUnit (mf : Measurable f) (hf : ∀ z, f z ∈ Set.Icc (0:ℝ) 1) : Test f :=
  ⟨mf,1,zero_lt_one,fun z => by rw [abs_of_nonneg (hf z).1]; exact (hf z).2⟩

theorem Test.int (h : Test f) {ν : Measure Z} [IsFiniteMeasure ν] : Integrable f ν := by
  obtain ⟨M,_,b⟩ := h.bound
  exact Integrable.of_bound h.meas.aestronglyMeasurable M
    (Eventually.of_forall fun z => by simpa using b z)

theorem Test.comp (h : Test f) {x : X → Z} (mx : Measurable x) : Test (fun u => f (x u)) := by
  obtain ⟨M,p,b⟩ := h.bound
  exact ⟨h.meas.comp mx,M,p,fun u => b (x u)⟩

theorem Test.sub (hf : Test f) (hg : Test g) : Test (fun z => f z - g z) := by
  obtain ⟨M,p,b⟩ := hf.bound
  obtain ⟨N,q,c⟩ := hg.bound
  exact ⟨hf.meas.sub hg.meas,M+N,add_pos p q,fun z =>
    (abs_sub _ _).trans (add_le_add (b z) (c z))⟩

theorem Test.mul (hf : Test f) (hg : Test g) : Test (fun z => f z * g z) := by
  obtain ⟨M,p,b⟩ := hf.bound
  obtain ⟨N,q,c⟩ := hg.bound
  refine ⟨hf.meas.mul hg.meas,M*N,mul_pos p q,fun z => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (b z) (c z) (abs_nonneg _) p.le

theorem Test.div (hf : Test f) (c : ℝ) : Test (fun z => f z / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (testConst c⁻¹)

structure Score (μ : Measure Z) (s : Z → ℝ) : Prop extends Test s where
  center : ∫ z, s z ∂μ = 0

def tilt (s : Z → ℝ) (t : ℝ) (z : Z) := 1 + t*s z

theorem Test.tilted (h : Test s) (t : ℝ) : Test (tilt s t) := by
  unfold tilt
  simpa only [neg_mul,sub_neg_eq_add] using
    (testConst 1).sub ((testConst (-t)).mul h)

theorem Test.positive (h : Test s) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z, 0 < tilt s t z := by
  obtain ⟨M,p,b⟩ := h.bound
  have lim : Tendsto (fun t : ℝ => |t| *M) (𝓝 0) (𝓝 (|0| *M)) :=
    tendsto_id.abs.mul_const _
  filter_upwards [lim.eventually_lt_const (by simp : |(0:ℝ)| *M < 1)] with t ht
  intro z
  have le : |t*s z| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (b z) (abs_nonneg _)).trans_lt ht
  unfold tilt
  linarith [(abs_lt.mp le).1]

theorem densityMass [IsFiniteMeasure μ] (h : Test f) (nn : ∀ z, 0 ≤ f z) :
    μ.withDensity (fun z => ENNReal.ofReal (f z)) Set.univ =
      ENNReal.ofReal (∫ z, f z ∂μ) := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal h.int (Eventually.of_forall nn)]

theorem densityIntegral (h : Test f) (nn : ∀ z, 0 ≤ f z) (g : Z → ℝ) :
    (∫ z, g z ∂μ.withDensity (fun z => ENNReal.ofReal (f z))) = ∫ z, f z * g z ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nn _),smul_eq_mul]

variable [IsProbabilityMeasure μ]

theorem Score.law (h : Score μ s) :
    ∀ᶠ t in 𝓝 (0:ℝ), (∀ z, 0 < tilt s t z) ∧
      IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (tilt s t z))) := by
  filter_upwards [h.positive] with t ht
  refine ⟨ht,⟨?_⟩⟩
  rw [densityMass (h.tilted t) (fun z => (ht z).le)]
  unfold tilt
  rw [integral_add (integrable_const _) (h.int.const_mul t),integral_const_mul,h.center]
  simp

theorem tiltMoment (hs : Test s) (hf : Test f) (t : ℝ) :
    (∫ z, tilt s t z * f z ∂μ) = (∫ z, f z ∂μ) + t * ∫ z, s z * f z ∂μ := by
  simp only [tilt,add_mul,one_mul,mul_assoc]
  rw [integral_add hf.int ((hs.mul hf).int.const_mul t), integral_const_mul]

end
end CausalEconometrics.Efficiency
