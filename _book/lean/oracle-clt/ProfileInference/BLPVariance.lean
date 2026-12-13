import ProfileInference.BLPRows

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

theorem rowLimit (s : Sample P μ U) (a : M.Approx P U F) (j : I) :
    TendstoInMeasure P (M.err U F j) atTop 0 := by
  have mh := M.hcMeas s a j
  have mi := M.mi j
  have mu := s.meas
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    unfold err scoreMean
    fun_prop)).2
  intro ns mono
  obtain ⟨r,hr,ae⟩ := ProfileInference.simultaneous P _ (M.consistent s a) ns mono
  obtain ⟨l,hl,al⟩ := (a.second.comp (mono.comp hr).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨r ∘ l,hr.comp hl,?_⟩
  have raw := strong s (M.mr.pow_const (2:ℕ)) M.moment.integrable_sq
  filter_upwards [ae,al,raw,M.designLimit s] with t he hd hv hg
  let u := ns ∘ r ∘ l
  have top : Tendsto u atTop atTop := (mono.comp (hr.comp hl)).tendsto_atTop
  let B := fun m => M.bread U (u m) t
  let A := (gram μ M.x)⁻¹
  have c : Tendsto (fun m => total (M.fitted U F (u m) t - M.b)) atTop (𝓝 0) :=
    totalLim (fun k => (he k).comp hl.tendsto_atTop)
  have b : Tendsto (fun m => size (B m)) atTop (𝓝 (size A)) :=
    sizeLim (fun i k => (hg.2 i k).comp top)
  have e : Tendsto (fun m => size (B m - A)) atTop (𝓝 0) := by
    have h : Tendsto (fun m => size (B m - A)) atTop (𝓝 (size (A-A))) :=
      sizeLim (fun i k => ((hg.2 i k).comp top).sub_const (A i k))
    simpa [size] using h
  have lev : Tendsto (fun m => size (B m) / u m) atTop (𝓝 0) :=
    b.div_atTop (tendsto_natCast_atTop_atTop.comp top)
  have d : Tendsto (fun m => scoreMean (u m) (fun i => (M.delta U F (u m) i t)^2))
      atTop (𝓝 0) := hd
  have v : Tendsto (fun m => scoreMean (u m) (fun i => M.residual (U i t)^2))
      atTop (𝓝 (∫ z, M.residual z ^ 2 ∂μ)) := hv.comp top
  have bound := ((((e.add (lev.mul_const (size A))).pow 2).const_mul 8).mul v).add
    (((b.pow 2).const_mul 16).mul (d.add (c.pow 2)))
  simp only [zero_mul,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at bound
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
  · exact Eventually.of_forall fun _ => by
      simp only [Function.comp_apply,err,scoreMean]; positivity
  filter_upwards [top.eventually (eventually_gt_atTop 0),
    lev.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with m hm hm'
  exact M.errorBound U F j (u m) t hm hm'.le

def variance (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (j : I) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => (M.hc3 U F j n i t)^2)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem varMeas (s : Sample P μ U) (a : M.Approx P U F) (j : I) (n : ℕ) :
    Measurable (M.variance U F j n) := by
  have m := M.hcMeas s a j
  unfold variance scoreMean
  fun_prop

theorem varianceLimit (s : Sample P μ U) (a : M.Approx P U F) (j : I) :
    TendstoInMeasure P (M.variance U F j) atTop (fun _ => Var[M.influence j; μ]) := by
  rw [variance_eq_sub (M.influenceLp j),M.center,zero_pow (by decide : 2 ≠ 0),sub_zero]
  have raw := strong s ((M.mi j).pow_const (2:ℕ)) (M.influenceLp j).integrable_sq
  apply fittedScoreVarianceLimit P _ _ _ _ (fun n => (M.varMeas s a j n).aestronglyMeasurable)
    raw (M.rowLimit s a j)
  intro n t
  simpa only [variance,err,scoreMean,Pi.pow_apply,Finset.expect_eq_sum_div_card,
    Finset.card_range] using fittedScoreMomentBound (Finset.range n)
      (fun i => M.hc3 U F j n i t) (fun i => M.influence j (U i t))

end Model

end
end CausalEconometrics.BLP
