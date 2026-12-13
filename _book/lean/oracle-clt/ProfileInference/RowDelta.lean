import ProfileInference.RowLimit

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → I → ℝ} {q : ℕ → I → ℝ} {p : I → ℝ}
    {F : (I → ℝ) → ℝ} {D : (I → ℝ) →L[ℝ] ℝ}

def noise (X : ℕ → Ω → I → ℝ) (q : ℕ → I → ℝ) (n : ℕ) (w : Ω) :=
  Real.sqrt n • (X n w - q n)

/-- Only finitely many projections are needed, so their conditional
limits hold together outside one null set of studies. -/
structure Projected (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → I → ℝ) (q : ℕ → I → ℝ) : Prop where
  meas : ∀ n, Measurable (X n)
  coord : ∀ i : I, ∃ v : NNReal, TendstoInDistribution
    (fun n w => noise X q n w i) atTop id (fun _ => P) (gaussianReal 0 v)

theorem Projected.product (h : Projected P X q) {Y : ℕ → Ω → ℝ}
    (my : ∀ n, Measurable (Y n)) (small : TendstoInMeasure P Y atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Y n ω • noise X q n ω) atTop 0 := by
  have coord (i : I) : TendstoInMeasure P
      (fun n ω => Y n ω * noise X q n ω i) atTop 0 := by
    obtain ⟨_,law⟩ := h.coord i
    exact smallProduct law my small
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ?_)).mpr
  · intro ns inc
    obtain ⟨s,hs,lim⟩ := ProfileInference.simultaneous P _ coord ns inc
    refine ⟨s,hs,?_⟩
    filter_upwards [lim] with ω hw
    exact tendsto_pi_nhds.mpr hw
  · have m : Measurable (noise X q n) :=
      ((h.meas n).sub measurable_const).const_smul (Real.sqrt n)
    exact ((my n).smul m).aestronglyMeasurable

theorem Projected.meanLimit (h : Projected P X q) (limq : Tendsto q atTop (𝓝 p)) :
    TendstoInMeasure P (fun n => X n) atTop (fun _ => p) := by
  have lim : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have tiny : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt n)⁻¹)
      atTop (fun _ => 0) := tendstoInMeasure_of_tendsto_ae
    (fun _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => lim)
  have prod := h.product (fun _ => measurable_const) tiny
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (h.meas n).aestronglyMeasurable)).mpr
  intro ns inc
  obtain ⟨s,hs,ae⟩ := (prod.comp inc.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s,hs,?_⟩
  filter_upwards [ae] with ω hw
  have top := (inc.comp hs).tendsto_atTop
  have total := hw.add (limq.comp top)
  rw [Pi.zero_apply,zero_add] at total
  apply total.congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < ns (s n) at hn
  have pos : 0 < Real.sqrt (ns (s n)) := by positivity
  simp only [Function.comp_apply,noise,inv_smul_smul₀ pos.ne',sub_add_cancel]

theorem Projected.ratioLimit (h : Projected P X q) (limq : Tendsto q atTop (𝓝 p)) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (p)) :
    TendstoInMeasure P (fun n ω => ratio F D (X n ω) (q n))
      atTop (fun _ => 0) := by
  have meas (n) := h.meas n
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ?_)).mpr
  · intro ns inc
    obtain ⟨s,hs,ae⟩ := ((h.meanLimit limq).comp inc.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s,hs,?_⟩
    filter_upwards [ae] with ω hw
    have x : Tendsto (fun n => X (ns (s n)) ω) atTop
        (𝓝 (p)) := hw
    have y : Tendsto (fun n => q (ns (s n))) atTop
        (𝓝 (p)) := limq.comp (inc.comp hs).tendsto_atTop
    have z := x.prodMk_nhds y
    have t := (ratioVanish df).comp z
    unfold Function.comp at t
    exact t
  · unfold ratio
    exact (show Measurable _ by fun_prop).aestronglyMeasurable

theorem Projected.delta (h : Projected P X q) (limq : Tendsto q atTop (𝓝 p))
    {v : NNReal} (law : TendstoInDistribution (fun n w => D (noise X q n w))
      atTop id (fun _ => P) (gaussianReal 0 v)) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (p)) :
    TendstoInDistribution (fun (n : ℕ) w => Real.sqrt n * (F (X n w) - F (q n))) atTop id (fun _ => P)
      (gaussianReal 0 (v)) := by
  have meas (n) := h.meas n
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ law
  · have prod := h.product (fun n => by unfold ratio; fun_prop) (h.ratioLimit limq mf df)
    rw [tendstoInMeasure_iff_norm] at prod ⊢
    intro ε pos
    apply (prod ε pos).congr
    intro n
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq,Pi.sub_apply,Pi.zero_apply,sub_zero,noise,map_smul,smul_eq_mul,← mul_sub,norm_smul,ratio,norm_mul,Real.norm_eq_abs,
      abs_div,abs_abs,abs_norm]
    by_cases eq : X n ω = q n
    · simp [eq]
    · have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr eq)
      field_simp
  · intro n
    exact (measurable_const.mul ((mf.comp (meas n)).sub measurable_const)).aemeasurable


end
end CausalEconometrics.FrontDoor
