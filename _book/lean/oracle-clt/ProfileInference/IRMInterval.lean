import ProfileInference.IRMScore

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.IRM
open ATT Influence CrossFit
noncomputable section
variable {X Z Ω K : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {δ : ℝ} {H : Population X μ δ} {J : Treated H} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}

variable {B : ℕ → ℕ → Ω → ℝ} {D : Z → ℝ} {θ : ℝ}

omit [IsProbabilityMeasure μ] in
theorem pooledWald (e : Expansion P μ U D (avg B) (demean B) θ)
    (s : Sample P μ U) (pos : 0 < Var[D; μ]) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (avg B) (se B) θ (Real.sqrt (Var[D; μ])) z := by
  let σ : NNReal := ⟨Real.sqrt (Var[D; μ]),Real.sqrt_nonneg _⟩
  have sp : 0 < (σ:ℝ) := Real.sqrt_pos.mpr pos
  have eq : (Var[D; μ]).toNNReal = σ^2 := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ pos.le,NNReal.coe_pow]
    exact (Real.sq_sqrt pos.le).symm
  obtain ⟨v,clt⟩ := e.limit s
  rw [eq] at clt
  have ms (n) : Measurable (se B n) := by
    have mf := e.mf
    unfold se meat scoreMean
    fun_prop
  apply Bootstrap.waldFromScale σ sp ms (by simp [se]) _ clt z hz
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (measurable_const.mul (ms n)).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨a,ha,ae⟩ := (v.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨a,ha,?_⟩
  filter_upwards [ae] with t ht
  apply ht.sqrt.congr'
  filter_upwards [(mono.tendsto_atTop.comp ha.tendsto_atTop).eventually
    (eventually_gt_atTop 0)] with j hj
  change 0 < ns (a j) at hj
  simp only [Function.comp_apply,Pi.mul_apply,se,meatEq,Real.sqrt_div' _ (Nat.cast_nonneg _)]
  rw [mul_div_cancel₀ _ (by positivity : Real.sqrt (ns (a j)) ≠ 0)]

variable [Fintype K]

/-- One pooled split, binary treatment and bounded outcomes. Both products
use the same raw treatment error. -/
theorem doubleMLIRM (J : Treated H) (Q F G : ∀ k, Rule X Z split k)
    (s : Sample P μ U)
    (r₀ : ∀ k, PredictionRates P (raw H (Q k) U) (out H (F k) U))
    (r₁ : ∀ k, PredictionRates P (raw H (Q k) U) (out J.reverse (G k) U)) :
    let B := rows J Q F G U
    let v := Var[J.ateIF; μ]
    Efficiency.Efficient P μ U (Efficiency.ate J) (avg B) v ∧
    TendstoInMeasure P (meat B) atTop (fun _ => v) ∧
    TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (avg B n t - J.ate)) atTop
      id (fun _ => P) (gaussianReal 0 v.toNNReal) ∧
    (0 < v → ∀ z : ℝ, 0 ≤ z → WaldLimits P (avg B) (se B) J.ate (Real.sqrt v) z) := by
  intro B v
  have a := accurate J.overlap r₀
  have b := reverseAccurate J r₁
  have e : Expansion P μ U J.ateIF (avg B) (demean B) J.ate := J.armExpansion s a b
  refine ⟨Efficiency.ateEfficient s a b,?_,(e.limit s).2,pooledWald e s⟩
  simp only [show meat B = fun n t => scoreSpread n (fun i => demean B n i t)
    from funext fun n => funext (meatEq B n)]
  exact (e.limit s).1

end
end CausalEconometrics.IRM
