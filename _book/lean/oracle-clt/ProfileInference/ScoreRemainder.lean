import ProfileInference.ScoreSample

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Vec I} {b : ℕ → Ω → Vec J}

theorem Regular.factor (h : Regular F c θ μ) :
    Measurable (fun z : Vec J × Vec I => modulus F c θ μ z.1 z.2) := by
  have ms := (systemSmooth h.smooth).continuous.measurable
  have mc := h.target.continuous.measurable
  have m : Measurable (fun z : Vec J × Vec I => F z.1 z.2) := ms
  unfold modulus Bootstrap.ratio relative deviation
  fun_prop

theorem Regular.vanish (h : Regular F c θ μ) (s : Sample P X μ) (f : Fit P X F θ b) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      modulus F c θ μ (b n ω) (avg X n ω) • (Real.sqrt n • F θ (avg X n ω))) atTop 0 := by
  let Y := fun n ω => modulus F c θ μ (b n ω) (avg X n ω)
  have my (n) : Measurable (Y n) := by
    have z := h.factor.comp ((f.meas n).prodMk (s.measAvg n))
    simpa only [Y,Function.comp_def] using! z
  have small : TendstoInMeasure P Y atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n => (my n).aestronglyMeasurable)
    filter_upwards [f.consistent,s.limit] with ω hb hm
    have w := h.small.comp (hb.prodMk_nhds hm)
    simpa only [Function.comp_def,Y] using! w
  let Q := fun (j : J) (n : ℕ) ω => Y n ω * (Real.sqrt n * F θ (avg X n ω) j)
  have coord (j : J) : TendstoInMeasure P (Q j) atTop 0 := by
    let A := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) j).comp (F θ)
    have e : A μ = 0 := by simp [A,h.center]
    have w := Bootstrap.smallProduct (s.normal e) my small
    exact w
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ?_)).mpr
  · intro ns hn
    obtain ⟨r,hr,ae⟩ := ProfileInference.simultaneous P Q coord ns hn
    refine ⟨r,hr,?_⟩
    filter_upwards [ae] with ω hω
    exact tendsto_pi_nhds.mpr hω
  · exact ((my n).smul (((F θ).continuous.measurable.comp
      (s.measAvg n)).const_smul (Real.sqrt n))).aestronglyMeasurable

theorem Regular.remainder (h : Regular F c θ μ) (s : Sample P X μ) (f : Fit P X F θ b) :
    TendstoInMeasure P ((fun (n : ℕ) ω => Real.sqrt n * (c (b n ω) - c θ)) -
      (fun (n : ℕ) ω => Real.sqrt n * influence F c θ μ (avg X n ω))) atTop 0 := by
  have meas (n : ℕ) := h.target.continuous.measurable.comp (f.meas n)
  have mi (n : ℕ) := (influence F c θ μ).continuous.measurable.comp (s.measAvg n)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((measurable_const.mul ((meas n).sub measurable_const)).sub
      (measurable_const.mul (mi n))).aestronglyMeasurable)).mpr
  intro k hk
  obtain ⟨l,hl,ae⟩ := (f.accuracy.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨r,hr,az⟩ := ((h.vanish s f).comp (hk.comp hl).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l ∘ r,hl.comp hr,?_⟩
  let u := k ∘ l ∘ r
  have ht : Tendsto u atTop atTop := (hk.comp (hl.comp hr)).tendsto_atTop
  filter_upwards [ae,az,s.limit,f.consistent] with ω ha hz hm hb
  have pair := (hb.comp ht).prodMk_nhds (hm.comp ht)
  have lim := ((h.small.comp pair).add_const ‖sensitivity F c θ μ‖).mul
    (ha.comp hr.tendsto_atTop)
  have top := lim.add hz.norm
  simp only [Pi.zero_apply,mul_zero,norm_zero,add_zero] at top
  apply squeeze_zero_norm' _ top
  filter_upwards [pair.eventually h.bound] with n hn
  have hp : 0 ≤ modulus F c θ μ (b (u n) ω) (avg X (u n) ω) := by
    unfold modulus Bootstrap.ratio relative
    positivity
  have e := hn _ (Real.sqrt_nonneg (u n))
  dsimp only [Function.comp_apply,Pi.sub_apply] at e ⊢
  dsimp only [u,Function.comp_apply] at hp
  rw [norm_smul (modulus _ _ _ _ _ _),Real.norm_of_nonneg hp]
  exact e

end
end CausalEconometrics.QMLInference
