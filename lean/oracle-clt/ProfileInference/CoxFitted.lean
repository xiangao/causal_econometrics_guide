import ProfileInference.CoxExponential

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} [IsProbabilityMeasure P] {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}
  {b : J → ℝ} {f g : (J → ℝ) → ℝ}
  {Λ : Measure ℝ}

namespace Regular
variable (h : D.Regular P τ) (data : Sample μ P U)
include h data

omit [IsProbabilityMeasure P] in
theorem markedMeas {c : Ω → J → ℝ} (mc : ∀ k, Measurable (fun ω => c ω k))
    (n i : ℕ) (mf : Measurable f) :
    Measurable (fun ω => D.emp (fun j => U j ω) (D.tiltMark (c ω) f) n i) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j _
  have my (k) := h.my.comp (data.meas k)
  refine Measurable.ite (measurableSet_le (my i) (my j)) ?_ measurable_const
  exact (Finset.measurable_sum _ fun k _ =>
    ((h.mx k).comp (data.meas j)).mul (mc k)).exp.mul
      ((mf.comp (Measurable.of_eval h.mx)).comp (data.meas j))

omit [IsProbabilityMeasure P] in
theorem meanMeas {c : Ω → J → ℝ} (mc : ∀ k, Measurable (fun ω => c ω k))
    (n i : ℕ) (mf : Measurable f) :
    Measurable (fun ω => D.sampleAvg (fun j => U j ω) (c ω) f n i) := by
  simp_rw [ratio]
  exact (h.markedMeas data mc n i mf).div (h.markedMeas data mc n i measurable_const)

omit [IsProbabilityMeasure P] in
theorem scoreMeas (b : J → ℝ) (n : ℕ) (j : J) :
    Measurable (fun ω => D.scoreAt U (fun _ _ _ => 0) b n ω j) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact Measurable.ite (data.meas i h.eventSet)
    (((h.mx j).comp (data.meas i)).sub (h.meanMeas data (c := fun _ => b)
      (fun _ => measurable_const) n i (measurable_pi_apply j))) measurable_const

omit [IsProbabilityMeasure P] in
theorem infoMeas {c : Ω → J → ℝ} (mc : ∀ k, Measurable (fun ω => c ω k)) (n : ℕ) :
    Measurable (fun ω j k => D.computed U (fun _ _ _ => 0) n ω (c ω) j k) := by
  refine Measurable.of_eval fun j => Measurable.of_eval fun k => ?_
  simp only [computed,hessian,Matrix.of_apply,scoreMean]
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  have a := h.meanMeas data mc n i (measurable_pi_apply j)
  have v := h.meanMeas data mc n i (measurable_pi_apply k)
  have w := h.meanMeas data mc n i ((measurable_pi_apply j).mul (measurable_pi_apply k))
  exact Measurable.ite (data.meas i h.eventSet) (w.sub (a.mul v)) measurable_const

omit h data in
theorem unscale {v : ℕ → J → ℝ}
    (q : Tendsto (fun (n : ℕ) j => Real.sqrt n * v n j) atTop (𝓝 0)) :
    Tendsto (fun n => size (v n)) atTop (𝓝 0) := by
  have t (j : J) : Tendsto (fun n => |v n j|) atTop (𝓝 0) := by
    have l : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have u := (l.mul (tendsto_pi_nhds.mp q j)).abs
    rw [zero_mul,abs_zero] at u
    apply u.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
    rw [inv_mul_cancel_left₀ (by positivity : Real.sqrt n ≠ 0)]
  simpa [size] using tendsto_finsetSum univ (fun j _ => t j)

variable {T : ℕ → Ω → J → ℝ}
  (law : D.Hazard P τ b Λ) (full : D.Full P τ)
  (meas : ∀ n j, Measurable (fun ω => T n ω j))
  (accurate : ∀ᵐ ω ∂μ, Tendsto (fun n =>
    normalized (D.residual U (fun _ _ _ => 0) T) n ω) atTop (𝓝 0))
include law full meas accurate

theorem solution : D.Solution μ U (fun _ _ _ => 0) b T := by
  have ok (n : ℕ) : Valid (fun _ => 0) n := fun _ _ => ⟨le_rfl,one_pos⟩
  refine ⟨Eventually.of_forall (fun _ => ok),meas,h.scoreMeas data b,
    fun n => h.infoMeas data (meas n) n,?_,accurate⟩
  apply h.consistent law full data _ _ (Eventually.of_forall fun _ => Eventually.of_forall ok)
  filter_upwards [accurate] with ω l
  exact unscale (v := fun n => D.residual U (fun _ _ _ => 0) T n ω) l

end Regular
end Design

end
end CausalEconometrics.Cox
