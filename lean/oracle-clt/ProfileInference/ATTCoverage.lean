import ProfileInference.ATTVariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {A S : ℕ → Ω → ℝ} {θ t : ℝ} {F : ℕ → ℕ → Ω → ℝ}

/-- Linearize before division. On the exceptional samples without treated
observations the quotient convention is immaterial to the limit. -/
theorem Study.ratioLimit (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P S F) :
    TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n * (estimate A F n ω - θ))
      atTop id (fun _ => P)
      (gaussianReal 0 ((Var[centered A S θ 0; P]).toNNReal / ⟨t^2,sq_nonneg t⟩)) := by
  have ma := h.ma
  let oracle := fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
    ((∑ i ∈ Finset.range n, centered A S θ i ω) - n * 0)
  let fitted := fun (n : ℕ) ω => Real.sqrt n *
    (scoreMean n (fun i => F n i ω) - share A n ω * θ)
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := centered A S θ)
    HasLaw.id h.moment h.indep h.ident
  rw [h.center] at clt
  have small : TendstoInMeasure P (fitted - oracle) atTop 0 := by
    refine TendstoInMeasure.congr (fun n => Eventually.of_forall fun ω => ?_) (by rfl) rate
    by_cases hn : n = 0
    · simp [hn,oracle,fitted]
    have hp : (0 : ℝ) < n := by positivity
    simp only [Pi.sub_apply,oracle,fitted,share,scoreMean,centered,
      Finset.sum_sub_distrib,← Finset.sum_mul]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring
  have mshare (n) : Measurable (share A n) := by unfold share scoreMean; fun_prop
  have mfit (n) : Measurable (fitted n) := by dsimp [fitted,scoreMean]; fun_prop
  have law := fittedATTShareLimit P oracle fitted (share A) t h.pos _ clt small
    (tendstoInMeasure_of_tendsto_ae (fun n => (mshare n).aestronglyMeasurable) h.shareLimit)
    (fun n => (mfit n).aemeasurable) (fun n => (mshare n).aemeasurable)
  have me (n) : Measurable (estimate A F n) := by unfold estimate scoreMean; fun_prop
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ law _
    (fun n => by fun_prop)
  apply tendstoInMeasure_of_tendsto_ae (fun n => by
    apply Measurable.aestronglyMeasurable
    simp only [Pi.sub_apply]; fun_prop)
  filter_upwards [h.shareLimit] with ω ha
  apply tendsto_const_nhds.congr'
  filter_upwards [ha.eventually (lt_mem_nhds h.pos)] with n hn
  change 0 < share A n ω at hn
  simp only [Pi.sub_apply,Pi.zero_apply,estimate,fitted]
  field_simp
  ring

/-- The reported standard error is the sample SD of the fitted influence
values divided by sqrt(n). σ is the population SD after normalization. -/
theorem Study.inference (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P S F) (mse : smallSquare P S F)
    (σ : NNReal) (pos : 0 < (σ : ℝ))
    (variance : Var[centered A S θ 0; P] / t^2 = (σ : ℝ)^2)
    (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P (estimate A F) (fun n ω => scoreSE n (fun i => influence A F n i ω))
      θ σ z := by
  have ma := h.ma
  have consistent := h.varianceLimit mf rate mse
  rw [variance] at consistent
  have clt := h.ratioLimit mf rate
  have eq : (Var[centered A S θ 0; P]).toNNReal / ⟨t^2,sq_nonneg t⟩ = σ^2 := by
    apply NNReal.eq
    change ((Var[centered A S θ 0; P]).toNNReal : ℝ) / t^2 = ((σ^2 : NNReal) : ℝ)
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), NNReal.coe_pow]
    exact variance
  rw [eq] at clt
  apply Bootstrap.waldOfLimit σ pos _ consistent clt z hz
  intro n
  dsimp [scoreSpread,scoreMean,influence,residual,estimate,share]
  fun_prop

end
end CausalEconometrics.ATT
