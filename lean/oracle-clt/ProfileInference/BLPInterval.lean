import ProfileInference.BLPTarget
import ProfileInference.BLPVariance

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

def se (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (j : I) (n : ℕ) (t : Ω) :=
  Real.sqrt (M.variance U F j n t / n)

theorem hcWald (s : Sample P μ U) (a : M.Approx P U F) (j : I)
    (pos : 0 < Var[M.influence j; μ]) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (M.coef U F j) (M.se U F j) (M.b j)
      (Real.sqrt (Var[M.influence j; μ])) z := by
  let σ : NNReal := ⟨Real.sqrt (Var[M.influence j; μ]),Real.sqrt_nonneg _⟩
  have sp : 0 < (σ:ℝ) := Real.sqrt_pos.mpr pos
  have eq : (Var[M.influence j; μ]).toNNReal = σ^2 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ pos.le,NNReal.coe_pow]
    exact (Real.sq_sqrt pos.le).symm
  have clt := M.normalLimit s a j
  rw [eq] at clt
  have ms (n) : Measurable (M.se U F j n) := ((M.varMeas s a j n).div_const _).sqrt
  apply Bootstrap.waldFromScale σ sp ms (by simp [se]) _ clt z hz
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (measurable_const.mul (ms n)).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨r,hr,ae⟩ := ((M.varianceLimit s a j).comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r,hr,?_⟩
  filter_upwards [ae] with t ht
  apply ht.sqrt.congr'
  filter_upwards [(mono.comp hr).tendsto_atTop.eventually
    (eventually_gt_atTop 0)] with k hk
  change 0 < ns (r k) at hk
  simp only [Function.comp_apply,Pi.mul_apply,se,Real.sqrt_div' _ (Nat.cast_nonneg _)]
  rw [mul_div_cancel₀ _ (by positivity : Real.sqrt (ns (r k)) ≠ 0)]

/-- Equation 5, unweighted population and separate subjects. The contrast
is a coordinate of the supplied design, including the intercept if present. -/
theorem bestLinearProjection (s : Sample P μ U) (a : M.Approx P U F) {τ : Z → ℝ}
    (lp : MemLp τ 2 μ) (bridge : ∀ j, ∫ z, M.x j z * (τ z - M.score z) ∂μ = 0) :
    (∀ b, b ≠ M.b → M.loss τ M.b < M.loss τ b) ∧
    ∀ j, let v := Var[M.influence j; μ]
         TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (M.coef U F j n t - M.b j))
           atTop id (fun _ => P) (gaussianReal 0 v.toNNReal) ∧
         TendstoInMeasure P (M.variance U F j) atTop (fun _ => v) ∧
         (0 < v → ∀ z : ℝ, 0 ≤ z →
           WaldLimits P (M.coef U F j) (M.se U F j) (M.b j) (Real.sqrt v) z) :=
  ⟨M.uniqueProjection lp bridge,fun j =>
    ⟨M.normalLimit s a j,M.varianceLimit s a j,M.hcWald s a j⟩⟩

end Model

end
end CausalEconometrics.BLP
