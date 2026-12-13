import ProfileInference.ATTOracle

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {A S : ℕ → Ω → ℝ} {θ t : ℝ} {F : ℕ → ℕ → Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- Estimating the centering coefficient costs at most a squared estimation error. -/
theorem residualBound (binary : ∀ i ω, A i ω = 0 ∨ A i ω = 1)
    (n : ℕ) (ω : Ω) :
    scoreMean n (fun i => (residual A F n i ω - centered A S θ i ω)^2) ≤
      2 * scoreMean n (fun i => (F n i ω - S i ω)^2) + 2 * (estimate A F n ω - θ)^2 := by
  by_cases hn : n = 0
  · simp [hn,scoreMean]; positivity
  have hn' : (0 : ℝ) < n := by positivity
  unfold scoreMean
  rw [div_le_iff₀ hn',add_mul,mul_assoc,div_mul_cancel₀ _ hn'.ne']
  have const (c : ℝ) : c * n = ∑ _i ∈ Finset.range n, c := by
    simp [mul_comm]
  rw [Finset.mul_sum,const,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold residual centered
  rcases binary i ω with e|e <;> rw [e]
  · simp only [zero_mul,sub_zero]
    nlinarith [sq_nonneg (F n i ω - S i ω),sq_nonneg (estimate A F n ω - θ)]
  · nlinarith [sq_nonneg ((F n i ω - S i ω) + (estimate A F n ω - θ))]

theorem Study.residualLimit (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P S F) (mse : smallSquare P S F) :
    smallSquare P (centered A S θ) (residual A F) := by
  have ma := h.ma
  have ms := h.ms
  unfold smallSquare
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    dsimp [residual,estimate,share,centered,scoreMean]; fun_prop)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := (TendstoInMeasure.comp mse mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨sub',inc',ae'⟩ := ((h.estimateLimit mf rate).comp
    (mono.tendsto_atTop.comp inc.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨sub ∘ sub',inc.comp inc',?_⟩
  filter_upwards [ae,ae'] with ω he ht
  have upper := ((he.comp inc'.tendsto_atTop).const_mul 2).add
    (((ht.sub_const θ).pow 2).const_mul 2)
  simp only [Pi.zero_apply,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun j => by simp only [Pi.zero_apply,Function.comp_apply,scoreMean]; positivity)
    (fun j => residualBound h.binary _ _)

theorem spreadRatio (n : ℕ) (x : ℕ → ℝ) (d : ℝ) :
    scoreSpread n (fun i => x i / d) = scoreSpread n x / d^2 := by
  simp only [scoreSpread,scoreMean,div_pow,← Finset.sum_div]
  ring

/-- Consistency of the empirical variance before Bessel's correction. -/
theorem Study.varianceLimit (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P S F) (mse : smallSquare P S F) :
    TendstoInMeasure P (fun n ω => scoreSpread n (fun i => influence A F n i ω))
      atTop (fun _ => Var[centered A S θ 0; P] / t^2) := by
  have ma := h.ma
  have mr (n i) : Measurable (residual A F n i) := by
    unfold residual estimate share scoreMean
    fun_prop
  have lim := scoreSpreadLimit P _ h.moment (fun _ _ hij => h.indep.indepFun hij) h.ident
    (residual A F) (fun n i => (mr n i).aemeasurable) (h.residualLimit mf rate mse)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    dsimp [influence,share,scoreSpread,scoreMean]; fun_prop)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := (lim.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub,inc,?_⟩
  filter_upwards [ae,h.shareLimit] with ω hv ha
  apply (hv.div ((ha.comp (mono.tendsto_atTop.comp inc.tendsto_atTop)).pow 2)
    (pow_ne_zero _ h.pos.ne')).congr
  intro j
  exact (spreadRatio _ _ _).symm

end
end CausalEconometrics.ATT
