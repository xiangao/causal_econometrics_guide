import ProfileInference.Paired

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → S}
    {V : ℕ → S → I → ℝ} {v : S → I → ℝ}

theorem smallProduct {X Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (law : TendstoInDistribution X atTop id (fun _ => P) μ)
    (my : ∀ n, Measurable (Y n)) (small : TendstoInMeasure P Y atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Y n ω * X n ω) atTop 0 := by
  have prod := law.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ => z.2 * z.1) (by fun_prop) small (fun n => (my n).aemeasurable)
  apply tendstoInMeasure_iff_norm.mpr
  intro ε pos
  let E := {x : ℝ | ε ≤ ‖x‖}
  have me : MeasurableSet E := measurableSet_le measurable_const measurable_id.norm
  have zero : (μ.map (fun x : ℝ => (0:ℝ)*x)) E = 0 := by
    rw [Measure.map_apply (by fun_prop) me]
    simp [E,pos.not_ge]
  have bd : (μ.map (fun x : ℝ => (0:ℝ)*x)) (frontier E) = 0 :=
    measure_mono_null ((frontier_subset_closure).trans_eq
      (isClosed_le continuous_const continuous_id.norm).closure_eq) zero
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' prod.tendsto bd
  change Tendsto _ _ (𝓝 ((μ.map (fun x : ℝ => (0:ℝ)*x)) E)) at lim
  rw [zero] at lim
  apply lim.congr
  intro n
  change (P.map (fun ω => Y n ω * X n ω)) E = _
  rw [Measure.map_apply_of_aemeasurable (prod.forall_aemeasurable n) me]
  simp only [Pi.zero_apply,sub_zero]
  rfl

def errors (P : Measure Ω) (U : ℕ → Ω → S) (V : ℕ → S → I → ℝ) (n : ℕ) (ω : Ω) :=
  fluct U (V n) (target P U (V n)) n ω

theorem Paired.product (h : Paired P U V v) {Y : ℕ → Ω → ℝ}
    (my : ∀ n, Measurable (Y n)) (small : TendstoInMeasure P Y atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Y n ω • errors P U V n ω) atTop 0 := by
  have coord (i : I) : TendstoInMeasure P
      (fun n ω => Y n ω * errors P U V n ω i) atTop 0 :=
    smallProduct (h.linearLimit (ContinuousLinearMap.proj i)) my small
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ?_)).mpr
  · intro ns inc
    obtain ⟨s,hs,lim⟩ := ProfileInference.simultaneous P _ coord ns inc
    refine ⟨s,hs,?_⟩
    filter_upwards [lim] with ω hw
    exact tendsto_pi_nhds.mpr hw
  · have m : Measurable (errors P U V n) :=
      ((h.toSeeds.meanMeas (h.measV n) n).sub measurable_const).const_smul (Real.sqrt n)
    exact ((my n).smul m).aestronglyMeasurable

theorem Paired.meanLimit (h : Paired P U V v) :
    TendstoInMeasure P (fun n => mean U (V n) n) atTop (fun _ => target P U v) := by
  have lim : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have tiny : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt n)⁻¹)
      atTop (fun _ => 0) := tendstoInMeasure_of_tendsto_ae
    (fun _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => lim)
  have prod := h.product (fun _ => measurable_const) tiny
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (h.toSeeds.meanMeas (h.measV n) n).aestronglyMeasurable)).mpr
  intro ns inc
  obtain ⟨s,hs,ae⟩ := (prod.comp inc.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨s,hs,?_⟩
  filter_upwards [ae] with ω hw
  have top := (inc.comp hs).tendsto_atTop
  have total := hw.add (h.targetLimit.comp top)
  rw [Pi.zero_apply,zero_add] at total
  apply total.congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < ns (s n) at hn
  have pos : 0 < Real.sqrt (ns (s n)) := by positivity
  simp only [Function.comp_apply,errors,fluct,inv_smul_smul₀ pos.ne',sub_add_cancel]

def ratio (F : (I → ℝ) → ℝ) (D : (I → ℝ) →L[ℝ] ℝ) (x y : I → ℝ) :=
  ‖F x - F y - D (x-y)‖ / ‖x-y‖

variable {F : (I → ℝ) → ℝ} {D : (I → ℝ) →L[ℝ] ℝ}

theorem ratioVanish {p : I → ℝ} (df : HasStrictFDerivAt F D p) :
    Tendsto (fun z : (I → ℝ) × (I → ℝ) => ratio F D z.1 z.2) (𝓝 (p,p)) (𝓝 0) :=
  df.isLittleO.norm_norm.tendsto_div_nhds_zero

theorem Paired.ratioLimit (h : Paired P U V v) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (target P U v)) :
    TendstoInMeasure P (fun n ω => ratio F D (mean U (V n) n ω) (target P U (V n)))
      atTop (fun _ => 0) := by
  have meas (n) := h.toSeeds.meanMeas (h.measV n) n
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => ?_)).mpr
  · intro ns inc
    obtain ⟨s,hs,ae⟩ := (h.meanLimit.comp inc.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s,hs,?_⟩
    filter_upwards [ae] with ω hw
    have x : Tendsto (fun n => mean U (V (ns (s n))) (ns (s n)) ω) atTop
        (𝓝 (target P U v)) := hw
    have y : Tendsto (fun n => target P U (V (ns (s n)))) atTop
        (𝓝 (target P U v)) := h.targetLimit.comp (inc.comp hs).tendsto_atTop
    have z := x.prodMk_nhds y
    have t := (ratioVanish df).comp z
    unfold Function.comp at t
    exact t
  · unfold ratio
    exact (show Measurable _ by fun_prop).aestronglyMeasurable

def centered (P : Measure Ω) (U : ℕ → Ω → S) (V : ℕ → S → I → ℝ)
    (F : (I → ℝ) → ℝ) (n : ℕ) (ω : Ω) :=
  Real.sqrt n * (F (mean U (V n) n ω) - F (target P U (V n)))

theorem Paired.delta (h : Paired P U V v) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (target P U v)) :
    TendstoInDistribution (centered P U V F) atTop id (fun _ => P)
      (gaussianReal 0 (spread P U v D)) := by
  have meas (n) := h.toSeeds.meanMeas (h.measV n) n
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.linearLimit D)
  · have prod := h.product (fun n => by unfold ratio; fun_prop) (h.ratioLimit mf df)
    rw [tendstoInMeasure_iff_norm] at prod ⊢
    intro ε pos
    apply (prod ε pos).congr
    intro n
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq,Pi.sub_apply,Pi.zero_apply,sub_zero,centered,errors,
      fluct,map_smul,smul_eq_mul,← mul_sub,norm_smul,ratio,norm_mul,Real.norm_eq_abs,
      abs_div,abs_abs,abs_norm]
    by_cases eq : mean U (V n) n ω = target P U (V n)
    · simp [eq]
    · have ne := norm_ne_zero_iff.mpr (sub_ne_zero.mpr eq)
      field_simp
  · intro n
    exact (measurable_const.mul ((mf.comp (meas n)).sub measurable_const)).aemeasurable

end
end CausalEconometrics.Bootstrap
