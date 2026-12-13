import ProfileInference.PLRTarget

/-! Chapter 8 DoubleML with a single pooled split and no degrees of
freedom correction. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.PLR
open Influence ATT CrossFit
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {x : Z → X}
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : ℕ → Ω → Z} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K}
variable {A Y : Regression μ x}

theorem Equation.wald {D : Z → ℝ} {F G : ℕ → ℕ → Ω → ℝ} {θ d : ℝ}
    (h : Equation P μ U F G θ d D) (s : Sample P μ U)
    (positive : 0 < Var[D; μ]) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (ratio F G) (se F G) θ (Real.sqrt (Var[D; μ]/d^2)) z := by
  let v := Var[D; μ]/d^2
  have pos : 0 < v := div_pos positive (pow_pos h.pos _)
  let σ : NNReal := ⟨Real.sqrt v,Real.sqrt_nonneg _⟩
  have sp : 0 < (σ:ℝ) := Real.sqrt_pos.mpr pos
  have eq : (Var[D; μ]).toNNReal / ⟨d^2,sq_nonneg d⟩ = σ^2 := by
    apply NNReal.eq
    change ((Var[D; μ]).toNNReal : ℝ) / d^2 = ((σ^2 : NNReal) : ℝ)
    rw [Real.coe_toNNReal _ positive.le,NNReal.coe_pow]
    exact (Real.sq_sqrt pos.le).symm
  have clt := h.normal s
  rw [eq] at clt
  have ms (n) : Measurable (se F G n) := ((h.sandwichMeas n).div_const _).sqrt
  apply Bootstrap.waldFromScale σ sp ms (by simp [se]) _ clt z hz
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (measurable_const.mul (ms n)).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨a,ha,ae⟩ := ((h.varianceLimit s).comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨a,ha,?_⟩
  filter_upwards [ae] with t ht
  apply ht.sqrt.congr'
  filter_upwards [(mono.tendsto_atTop.comp ha.tendsto_atTop).eventually
    (eventually_gt_atTop 0)] with j hj
  change 0 < ns (a j) at hj
  simp only [Function.comp_apply,Pi.mul_apply,se,Real.sqrt_div' _ (Nat.cast_nonneg _)]
  rw [mul_div_cancel₀ _ (by positivity : Real.sqrt (ns (a j)) ≠ 0)]

variable [Fintype K] (L : ∀ k, Predictor A split k) (M : ∀ k, Predictor Y split k)

theorem crossExpansion (s : Sample P μ U) (r : ∀ k, Rates P U (L k) (M k)) :
    let b := ∫ z, product A Y z ∂μ
    Expansion P μ U (fun z => product A Y z - b) (avg (cross L M U))
      (demean (cross L M U)) b := by
  obtain ⟨e,g⟩ := crossRates L M s r
  exact meanExpansion s (productMeas _ _) (productLp _ _) rfl (crossMeas L M s) e g

omit [Fintype K] [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem denominatorBound (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) :
    |cross L L U n i t| ≤ 1 := by
  have h : evaluate L U n i t ∈ Set.Icc (0:ℝ) 1 := by
    unfold evaluate
    dsimp
    split
    · exact ((L _).good _ _).unit _
    · exact A.mean _
  have le := probabilityGap (A.response (U i t)) h
  rw [cross,abs_mul]
  simpa only [one_mul] using mul_le_mul le le (abs_nonneg _) zero_le_one

/-- Denominator and score use the same fitted treatment regression. -/
theorem pooledEquation (s : Sample P μ U) (pos : 0 < information A)
    (r : ∀ k, Rates P U (L k) (M k)) (sq : ∀ k, Rates P U (L k) (L k)) :
    Equation P μ U (cross L M U) (cross L L U) (target A Y) (information A) (oracle A Y) := by
  have num := crossExpansion L M s r
  have den := crossExpansion L L s sq
  refine ⟨crossMeas L M s,crossMeas L L s,denominatorBound L U,pos,
    expansionConsistent s den,?_⟩
  have h := num.combine s.meas den 1 (-(target A Y))
  have zero : (∫ z, product A Y z ∂μ) - target A Y*(∫ z, product A A z ∂μ) = 0 :=
    sub_eq_zero.mpr (div_mul_cancel₀ _ pos.ne').symm
  have eq : (fun z => (product A Y z - ∫ v, product A Y v ∂μ) -
      target A Y*(product A A z - ∫ v, product A A v ∂μ)) = oracle A Y := by
    funext z
    unfold oracle
    linarith only [zero]
  simp only [one_mul,neg_mul,← sub_eq_add_neg,zero,eq] at h
  exact h

/-- Root-n limit, consistency of n times the reported squared SE, and
coverage. The target need not equal the average treatment effect. -/
theorem doubleMLPLR (s : Sample P μ U) (pos : 0 < information A)
    (r : ∀ k, Rates P U (L k) (M k)) (sq : ∀ k, Rates P U (L k) (L k))
    (positive : 0 < Var[oracle A Y; μ]) (z : ℝ) (hz : 0 ≤ z) :
    let F := cross L M U
    let G := cross L L U
    let d := information A
    let v := Var[oracle A Y; μ]
    TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (ratio F G n t - target A Y))
      atTop id (fun _ => P) (gaussianReal 0 (v.toNNReal / ⟨d^2,sq_nonneg d⟩)) ∧
    TendstoInMeasure P (sandwich F G) atTop (fun _ => v/d^2) ∧
    WaldLimits P (ratio F G) (se F G) (target A Y) (Real.sqrt (v/d^2)) z := by
  have h := pooledEquation L M s pos r sq
  exact ⟨h.normal s,h.varianceLimit s,h.wald s positive z hz⟩

end
end CausalEconometrics.PLR
