import ProfileInference.CoxTransfer

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open scoped Matrix
open Influence
variable {J : Type} [Fintype J] [DecidableEq J]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def se (A : ℕ → Ω → Matrix J J ℝ) (j : J) (n : ℕ) (ω : Ω) :=
  Real.sqrt ((A n ω)⁻¹ j j / n)

theorem scaleLimit {H : Matrix J J ℝ} (rank : H.det ≠ 0)
    {A : ℕ → Ω → Matrix J J ℝ} (m : ∀ n, Measurable (fun ω j k => A n ω j k))
    (lim : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 H))
    (j : J) :
    (∀ n, Measurable (se A j n)) ∧
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * se A j n ω) atTop
      (fun _ => Real.sqrt (H⁻¹ j j)) := by
  have a (n) : Measurable (se A j n) := by
    unfold se
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    have q : Continuous (fun x : J → J → ℝ => Matrix.of x) := continuous_matrixOf.mpr continuous_id
    exact (((q.matrix_det.measurable.comp (m n)).inv.mul
      ((q.matrix_adjugate.matrix_elem j j).measurable.comp (m n))).div_const _).sqrt
  refine ⟨a,tendstoInMeasure_of_tendsto_ae (fun n =>
    (measurable_const.mul (a n)).aestronglyMeasurable) ?_⟩
  filter_upwards [lim] with ω l
  have t := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (invert rank l).2 j) j
  apply t.sqrt.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [se,Real.sqrt_div' _ (Nat.cast_nonneg _),mul_div_cancel₀ _ (by positivity : Real.sqrt n ≠ 0)]

theorem wald {H : Matrix J J ℝ} (rank : H.det ≠ 0)
    {A : ℕ → Ω → Matrix J J ℝ} (m : ∀ n, Measurable (fun ω j k => A n ω j k))
    (lim : ∀ᵐ ω ∂P, Tendsto (fun n => A n ω) atTop (𝓝 H))
    (j : J) (p : 0 < H⁻¹ j j) (T : ℕ → Ω → ℝ) (b : ℝ)
    (law : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (T n ω - b))
      atTop id (fun _ => P) (gaussianReal 0 (H⁻¹ j j).toNNReal)) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P T (se A j) b (Real.sqrt (H⁻¹ j j)) z := by
  let σ : NNReal := ⟨Real.sqrt (H⁻¹ j j),Real.sqrt_nonneg _⟩
  have e : (H⁻¹ j j).toNNReal = σ^2 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ p.le,NNReal.coe_pow]
    exact (Real.sq_sqrt p.le).symm
  rw [e] at law
  obtain ⟨a,g⟩ := scaleLimit rank m lim j
  exact Bootstrap.waldFromScale σ (Real.sqrt_pos.mpr p) a (by simp [se]) g law z hz

omit [Fintype J] [DecidableEq J] [IsProbabilityMeasure P] in
theorem hazardInterval (x b s z : ℝ) :
    Real.exp b ∈ Set.Icc (Real.exp (x-z*s)) (Real.exp (x+z*s)) ↔
    b ∈ Set.Icc (x-z*s) (x+z*s) := by simp

end
end CausalEconometrics.Cox
