import ProfileInference.LocalBound

/-! The derivative of the score-weighted characteristic function
accounts for the local shift in the influence-function sum. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Efficiency
open ATT
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z} {s f : Z → ℝ}
open Complex

def wave (u x : ℝ) : ℂ := exp (↑(u*x) * I)

theorem waveNorm (u x : ℝ) : ‖wave u x‖ = 1 := norm_exp_ofReal_mul_I _

theorem waveContinuous (u : ℝ) : Continuous (wave u) := by unfold wave; fun_prop

theorem waveAdd (u x y : ℝ) : wave u (x+y) = wave u x * wave u y := by
  simp only [wave,mul_add,ofReal_add,add_mul,exp_add]

theorem waveInt (u : ℝ) {g : Ω → ℝ} (mg : Measurable g) :
    Integrable (fun ω => wave u (g ω)) P :=
  Integrable.of_bound ((waveContinuous u).measurable.comp mg).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (waveNorm _ _).le)

omit [IsProbabilityMeasure P] in
theorem waveMap (u : ℝ) {g : Ω → ℝ} (mg : Measurable g) :
    charFun (P.map g) u = ∫ ω, wave u (g ω) ∂P := by
  rw [charFun_apply_real,integral_map mg.aemeasurable (by fun_prop)]
  simp only [wave,ofReal_mul]

theorem waveDerivative (u x t : ℝ) :
    HasDerivAt (fun r => wave u (r*x)) (wave u (t*x) * (↑(u*x) * I)) t := by
  unfold wave
  simpa using (((((hasDerivAt_id t).mul_const x).const_mul u).ofReal_comp).mul_const I).cexp

def transform (μ : Measure Z) (f s : Z → ℝ) (u t : ℝ) :=
  ∫ z, (s z : ℂ) * wave u (t*f z) ∂μ

theorem waveWeighted (ts : Test s) (tf : Test f) (u t : ℝ) :
    Integrable (fun z => (s z : ℂ) * wave u (t*f z)) μ := by
  obtain ⟨M,_,b⟩ := ts.bound
  apply Integrable.of_bound
    ((ts.meas.complex_ofReal.mul ((waveContinuous u).measurable.comp
      (measurable_const.mul tf.meas))).aestronglyMeasurable) M
  filter_upwards with z
  simpa [waveNorm] using b z

theorem transformZero (μ : Measure Z) (f s : Z → ℝ) (u : ℝ) :
    transform μ f s u 0 = ↑(∫ z, s z ∂μ) := by simp [transform,wave,integral_complex_ofReal]

theorem transformDerivative (ts : Test s) (tf : Test f) (u : ℝ) :
    HasDerivAt (transform μ f s u) (↑(∫ z, s z*f z ∂μ) * (u:ℂ) * I) 0 := by
  let F := fun t z => (s z : ℂ) * wave u (t*f z)
  let G := fun t z => (s z : ℂ) * (wave u (t*f z) * (↑(u*f z)*I))
  have b : Integrable (fun z => |s z| * (|u| * |f z|)) μ :=
    (ts.abs.mul ((testConst |u|).mul tf.abs)).int
  have sm := ts.meas
  have fm := tf.meas
  have mg : Measurable (G 0) := by unfold G wave; fun_prop
  have bd : ∀ᵐ z ∂μ, ∀ t ∈ Set.univ, ‖G t z‖ ≤ |s z| * (|u| * |f z|) := by
    filter_upwards with z
    intro t _
    simp [G,waveNorm]
  have hd : ∀ᵐ z ∂μ, ∀ t ∈ Set.univ, HasDerivAt (fun r => F r z) (G t z) t :=
    Eventually.of_forall fun z t _ => (waveDerivative u (f z) t).const_mul _
  have a := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := 0) (Filter.univ_mem)
    (Eventually.of_forall fun t => (waveWeighted ts tf u t (μ := μ)).aestronglyMeasurable)
    (waveWeighted ts tf u 0) mg.aestronglyMeasurable bd b hd).2
  have e (z) : G 0 z = ↑(s z*f z) * (u:ℂ) * I := by
    simp [G,wave]; ring
  simp_rw [e,integral_mul_const,integral_complex_ofReal] at a
  exact a

end
end CausalEconometrics.Efficiency
