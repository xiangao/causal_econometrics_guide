import ProfileInference.BLPModel

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}
namespace Model
variable (M : Model μ I)

def empirical (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) : Matrix I I ℝ :=
  Matrix.of fun j k => scoreMean n (fun i => M.x j (U i t) * M.x k (U i t))

def bread (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) := (M.empirical U n t)⁻¹

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem breadMeas (s : Sample P μ U) (n : ℕ) (j k : I) :
    Measurable (fun t => M.bread U n t j k) := by
  have a : Continuous (fun m : I → I → ℝ => Matrix.of m) :=
    continuous_matrixOf.mpr continuous_id
  have m : Measurable (fun t j k => M.empirical U n t j k) := by
    have mx := M.mx
    have mu := s.meas
    simp only [empirical, Matrix.of_apply,scoreMean]
    fun_prop
  simp only [bread,Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact (a.matrix_det.measurable.comp m).inv.mul
    ((a.matrix_adjugate.matrix_elem j k).measurable.comp m)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem strong (s : Sample P μ U) {g : Z → ℝ} (mg : Measurable g) (ig : Integrable g μ) :
    ∀ᵐ t ∂P, Tendsto (fun n => scoreMean n (fun i => g (U i t))) atTop
      (𝓝 (∫ z, g z ∂μ)) := by
  have law := ((s.law 0).identDistrib HasLaw.id).comp mg
  have h := strong_law_ae_real (fun i => g ∘ U i) (law.integrable_iff.mpr ig)
    (fun i j ne => (s.ind.indepFun ne).comp mg mg)
    (fun i => ((s.law i).identDistrib (s.law 0)).comp mg)
  rw [law.integral_eq] at h
  exact h

theorem productInt (j k : I) : Integrable (fun z => M.x j z * M.x k z) μ := by
  apply (integrable_const (1:ℝ)).mono' ((M.mx j).mul (M.mx k)).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (M.unit j z)).trans (M.unit k z)

omit [IsProbabilityMeasure P] in
theorem designLimit (s : Sample P μ U) :
    ∀ᵐ t ∂P, (∀ᶠ n in atTop, (M.empirical U n t).det ≠ 0) ∧
      ∀ j k, Tendsto (fun n => M.bread U n t j k) atTop (𝓝 ((gram μ M.x)⁻¹ j k)) := by
  have entry := fun j k => strong s ((M.mx j).mul (M.mx k)) (M.productInt j k)
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (entry j)] with t ht
  have h : Tendsto (fun n => M.empirical U n t) atTop (𝓝 (gram μ M.x)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr (ht j)
  have c : ContinuousAt (Inv.inv : Matrix I I ℝ → Matrix I I ℝ) (gram μ M.x) := by
    apply continuousAt_matrix_inv
    simp only [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ M.rank
  have d := continuous_id.matrix_det.continuousAt.tendsto.comp h
  refine ⟨d.eventually_ne M.rank,fun j k => ?_⟩
  exact ((continuous_id.matrix_elem j k).continuousAt.tendsto.comp (c.tendsto.comp h))

end Model

end
end CausalEconometrics.BLP
