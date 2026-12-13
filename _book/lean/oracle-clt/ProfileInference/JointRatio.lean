import ProfileInference.JointMean
import ProfileInference.Delta

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}
variable {A S : ℕ → Ω → ℝ} {θ t : ℝ} {F : ℕ → ℕ → Ω → ℝ}

/-- An explicit linearization is needed to pair the ATT with other
estimators on these subjects. A marginal CLT alone would lose covariance. -/
theorem Study.linearize (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P S F) :
    TendstoInMeasure P (fun (n : ℕ) ω => Real.sqrt n * (estimate A F n ω - θ -
      scoreMean n (fun i => centered A S θ i ω / t))) atTop 0 := by
  have ma := h.ma
  have ms := h.ms
  let Y := fun n ω => t - share A n ω
  have my (n) : Measurable (Y n) := by dsimp [Y,share,scoreMean]; fun_prop
  have small : TendstoInMeasure P Y atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (my n).aestronglyMeasurable)
    filter_upwards [h.shareLimit] with ω ha
    simpa only [sub_self] using ha.const_sub t
  have prod := Bootstrap.smallProduct (h.ratioLimit mf rate) my small
  apply pairLimit prod rate (fun n => by dsimp [estimate,share,scoreMean,centered]; fun_prop)
  filter_upwards [h.shareLimit] with ω ha
  intro k hk hp he
  have lim := (hp.add he).div_const t
  simp only [add_zero,zero_div] at lim
  apply lim.congr'
  filter_upwards [(ha.comp hk).eventually (lt_mem_nhds h.pos)] with j hj
  change 0 < share A (k j) ω at hj
  have pos := h.pos
  have id (r u v w : ℝ) (hu : 0 < u) :
      ((t-u)*(r*(v/u-θ)) + r*(v-w))/t = r*(v/u-θ-(w-u*θ)/t) := by
    field_simp
    ring
  have eq : scoreMean (k j) (fun i => centered A S θ i ω / t) =
      (scoreMean (k j) (fun i => S i ω) - share A (k j) ω * θ)/t := by
    simp only [centered,share,scoreMean,← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_mul]
    ring
  dsimp only [Y,estimate]
  rw [eq,show scoreMean (k j) (fun i => F (k j) i ω - S i ω) =
    scoreMean (k j) (fun i => F (k j) i ω) - scoreMean (k j) (fun i => S i ω)
      by simp [scoreMean,Finset.sum_sub_distrib,sub_div]]
  exact id _ _ _ _ hj

/-- Transfer empirical mean square consistency through the estimated
treated share. The oracle second moment obeys the strong law. -/
theorem Study.normalizedRows (h : Study P A S θ t) (mf : ∀ n i, Measurable (F n i))
    (rate : smallMean P S F) (mse : smallSquare P S F) :
    smallSquare P (fun i ω => centered A S θ i ω / t) (influence A F) := by
  have ma := h.ma
  have ms := h.ms
  have sq : Measurable (fun x : ℝ => x^2) := by fun_prop
  have raw := strong_law_ae_real (fun i ω => centered A S θ i ω ^ 2)
    h.moment.integrable_sq (fun _ _ ne => (h.indep.indepFun ne).comp sq sq)
    (fun i => (h.ident i).comp sq)
  unfold smallSquare
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    dsimp [influence,residual,estimate,share,scoreMean,centered]; fun_prop)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := (TendstoInMeasure.comp (h.residualLimit mf rate mse)
    mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub,inc,?_⟩
  filter_upwards [h.shareLimit,ae,raw] with ω ha he hx
  let k := ns ∘ sub
  have hk : Tendsto k atTop atTop := mono.tendsto_atTop.comp inc.tendsto_atTop
  have inv := (ha.comp hk).inv₀ h.pos.ne'
  have lim := (((inv.pow 2).const_mul 2).mul he).add
    ((((inv.sub_const t⁻¹).pow 2).const_mul 2).mul (hx.comp hk))
  simp only [Pi.zero_apply,mul_zero,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun j => by simp only [Pi.zero_apply,scoreMean]; positivity) (fun j => ?_)
  have le := squareCombo (k j) (share A (k j) ω)⁻¹ ((share A (k j) ω)⁻¹ - t⁻¹)
    (fun i => residual A F (k j) i ω - centered A S θ i ω) (fun i => centered A S θ i ω)
  refine le_trans (le_of_eq ?_) le
  congr 1
  funext i
  simp only [influence,div_eq_mul_inv,k,Function.comp_apply]
  ring

end
end CausalEconometrics.ATT
