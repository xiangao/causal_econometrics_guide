import ProfileInference.ATTModel

/-! Integrate the numerator discrepancy under the response law. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ}
namespace Population

attribute [local fun_prop] Population.mx Population.ma Population.my Population.mp Population.mm
variable [IsProbabilityMeasure μ] {H : Population X μ δ} {q f : X → ℝ}

theorem Fit.drift (h : H.Fit q f) :
    ∫ z, H.diff q f z ∂μ =
      ∫ z, (H.p (H.x z)-q (H.x z))*meanWeight (H.m (H.x z)) (q (H.x z)) (f (H.x z)) ∂μ := by
  have mq := h.mq
  have mf := h.mf
  let u := fun x => meanWeight (H.m x) (q x) (f x)
  let v := fun x => oddsError (H.p x) (q x)
  let d := fun z => (H.p (H.x z)-q (H.x z))*u (H.x z)
  have hd : Integrable d μ := h.propLp.integrable_mul h.meanLp
  have eq := (H.testTerms d u v (by dsimp [u,meanWeight]; fun_prop)
    (by dsimp [v,oddsError]; fun_prop) hd (h.meanLp.integrable (by norm_num))
    (h.oddsLp.integrable (by norm_num))).2
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  filter_upwards with z
  dsimp [diff,d,u,v]
  rw [changeFormula _ _ _ _ _ _ (H.pos.trans_le (H.overlap _)) (H.pos.trans_le (h.overlap _))]
  ring

def biasBound (δ e g : ℝ) := δ⁻¹ * (Real.sqrt e * Real.sqrt g)
def riskBound (δ e g : ℝ) := g/δ^2 + e/(4*δ^3)

theorem Fit.bias (h : H.Fit q f) :
    |∫ z, H.diff q f z ∂μ| ≤ biasBound δ (H.mse (H.p-q)) (H.mse (H.m-f)) := by
  rw [h.drift,← Real.norm_eq_abs]
  have prod := h.propLp.norm.integrable_mul h.moment.norm
  refine (norm_integral_le_of_norm_le (prod.const_mul δ⁻¹) ?_).trans ?_
  · filter_upwards with z
    simp only [Pi.mul_apply,Function.comp_apply,Pi.sub_apply,norm_mul,Real.norm_eq_abs,meanWeight]
    rw [mul_left_comm δ⁻¹]
    exact mul_le_mul_of_nonneg_left (weightBound H.pos (h.overlap _)) (abs_nonneg _)
  · rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr H.pos.le)
    have cs := integral_mul_norm_le_Lp_mul_Lq (f := (H.p-q) ∘ H.x) (g := (H.m-f) ∘ H.x)
      Real.HolderConjugate.two_two (by simpa using h.propLp) (by simpa using h.moment)
    simpa only [Pi.mul_apply,Real.rpow_two,Real.norm_eq_abs,sq_abs,Function.comp_apply,
      Real.sqrt_eq_rpow,mse] using cs

theorem Fit.weightIntegrable (h : H.Fit q f) :
    Integrable ((fun x => outcomeWeight (H.m x) (q x)
      (meanWeight (H.m x) (q x) (f x)) (oddsError (H.p x) (q x))) ∘ H.x) μ := by
  have mq := h.mq
  have h₁ := h.oddsLp.integrable_sq.bdd_mul (f := fun z => 1-2*H.m (H.x z))
    (c := 1) (by apply Measurable.aestronglyMeasurable; fun_prop) (by
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [(H.mean (H.x z)).1,(H.mean (H.x z)).2])
  have h₂ := (h.meanLp.integrable_mul h.oddsLp).bdd_mul (f := fun z => q (H.x z))
    (c := 1) (mq.comp H.mx).aestronglyMeasurable (by
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (h.prob _).1]
      exact (h.prob _).2)
  exact h₁.sub (h₂.const_mul 2)

/-- Control of the conditional second moment, including squared bias.
The proof establishes square integrability before comparing integrals. -/
theorem Fit.secondMoment (h : H.Fit q f) :
    MemLp (H.diff q f) 2 μ ∧
    (∫ z, H.diff q f z ^ 2 ∂μ) ≤ riskBound δ (H.mse (H.p-q)) (H.mse (H.m-f)) := by
  have mq := h.mq
  have mf := h.mf
  let u := fun x => meanWeight (H.m x) (q x) (f x)
  let v := fun x => oddsError (H.p x) (q x)
  let d := fun z => ((H.m-f) (H.x z))^2/δ^2 + ((H.p-q) (H.x z))^2/(4*δ^3)
  have hd : Integrable d μ := (h.moment.integrable_sq.div_const _).add
    (h.propLp.integrable_sq.div_const _)
  let G := fun z => d z + (H.a z - H.p (H.x z))*(-(1/4)*v (H.x z)^2) +
    (1-H.a z)*(H.y z - H.m (H.x z))*outcomeWeight (H.m (H.x z)) (q (H.x z))
      (u (H.x z)) (v (H.x z))
  have hg : Integrable G μ ∧ (∫ z, G z ∂μ) = ∫ z, d z ∂μ :=
    H.testTerms d (fun x => -(1/4)*(v x)^2) (fun x => outcomeWeight (H.m x) (q x) (u x) (v x))
      (by dsimp [v,oddsError]; fun_prop)
      (by dsimp [v,u,oddsError,meanWeight,outcomeWeight]; fun_prop) hd
      (h.oddsLp.integrable_sq.const_mul _) h.weightIntegrable
  have le (z) : H.diff q f z ^ 2 ≤ G z := by
    unfold diff
    rw [changeFormula _ _ _ _ _ _ (H.pos.trans_le (H.overlap _)) (H.pos.trans_le (h.overlap _))]
    exact (squareEnvelope _ _ (H.p (H.x z)) _ _ _ _ (H.binary z) (H.unit z) (h.prob _)).trans
      (add_le_add_left (add_le_add_left (overlapEnvelope _ _ H.pos (H.overlap _) (h.overlap _)) _) _)
  have sq : Integrable (fun z => H.diff q f z ^ 2) μ := by
    apply hg.1.mono' (((H.measurableDiff mq mf).pow_const 2).aestronglyMeasurable)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact le z
  refine ⟨(memLp_two_iff_integrable_sq (H.measurableDiff mq mf).aestronglyMeasurable).2 sq,
    (integral_mono sq hg.1 le).trans ?_⟩
  rw [hg.2]
  dsimp [d]
  erw [integral_add (h.moment.integrable_sq.div_const (δ^2))
    (h.propLp.integrable_sq.div_const (4*δ^3)),integral_div,integral_div]
  exact le_rfl

end Population
end
end CausalEconometrics.ATT
