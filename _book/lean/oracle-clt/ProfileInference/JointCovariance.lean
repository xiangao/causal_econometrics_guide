import ProfileInference.JointEffects

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}

/-- Empirical covariance before Bessel's correction. -/
def scoreCov (n : ℕ) (x y : ℕ → ℝ) :=
  scoreMean n (fun i => x i*y i) - scoreMean n x * scoreMean n y

theorem covFromDifference (n : ℕ) (x y : ℕ → ℝ) :
    (scoreSpread n x + scoreSpread n y - scoreSpread n (fun i => x i - y i))/2 =
      scoreCov n x y := by
  simp only [scoreSpread,scoreCov,scoreMean,sub_sq,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum]
  ring

variable {X Y : Z → ℝ} {T W : ℕ → Ω → ℝ} {F G : ℕ → ℕ → Ω → ℝ} {θ ψ : ℝ}

theorem Expansion.difference (s : Sample P μ U)
    (h : Expansion P μ U X T F θ) (g : Expansion P μ U Y W G ψ) :
    Expansion P μ U (fun z => X z - Y z) (fun n t => T n t - W n t)
      (fun n i t => F n i t - G n i t) (θ-ψ) := by
  simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using h.combine s.meas g 1 (-1)

theorem Expansion.covLimit (s : Sample P μ U)
    (h : Expansion P μ U X T F θ) (g : Expansion P μ U Y W G ψ) :
    TendstoInMeasure P (fun n t => scoreCov n (fun i => F n i t) (fun i => G n i t))
      atTop (fun _ => cov[X,Y; μ]) := by
  have mf := h.mf
  have mg := g.mf
  have hx := (h.limit s).1
  have hy := (g.limit s).1
  have hd := ((h.difference s g).limit s).1
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    dsimp [scoreCov,scoreMean]; fun_prop)).2
  intro ns mono
  obtain ⟨a,ha,ea⟩ := (hx.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,eb⟩ := (hy.comp (mono.tendsto_atTop.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨c,hc,ec⟩ := (hd.comp (mono.tendsto_atTop.comp
    (ha.tendsto_atTop.comp hb.tendsto_atTop))).exists_seq_tendsto_ae
  refine ⟨a ∘ b ∘ c,ha.comp (hb.comp hc),?_⟩
  filter_upwards [ea,eb,ec] with t e₁ e₂ e₃
  have lim := (((e₁.comp (hb.tendsto_atTop.comp hc.tendsto_atTop)).add
    (e₂.comp hc.tendsto_atTop)).sub e₃).div_const 2
  rw [show (Var[X; μ] + Var[Y; μ] - Var[fun z => X z - Y z; μ])/2 = cov[X,Y; μ] by
    rw [variance_fun_sub h.moment g.moment]; ring] at lim
  apply lim.congr
  intro j
  exact covFromDifference _ _ _

end
end CausalEconometrics.ATT
