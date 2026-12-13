import ProfileInference.RowDelta

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

variable {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → S}
    {R : ℕ → ℕ → Ω → ℕ} {v : S → I → ℝ}
    {F : (I → ℝ) → ℝ} {D : (I → ℝ) →L[ℝ] ℝ}

structure Study (P : Measure Ω) (U : ℕ → Ω → S) (v : S → I → ℝ) : Prop extends Seeds P U where
  feature : Measurable v
  third : MemLp (fun w => v (U 0 w)) 3 P

theorem Study.law (h : Study P U v) :
    ∀ᵐ w ∂P, Tendsto (fun n => mean U v n w) atTop (𝓝 (target P U v)) := by
  have coord (i : I) := averageLaw h.toSeeds ((measurable_pi_apply i).comp h.feature)
    ((h.third.continuousLinearMap_comp (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)).integrable (by norm_num))
  filter_upwards [ae_all_iff.mpr coord] with w hw
  apply tendsto_pi_nhds.mpr
  intro i
  have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).integral_comp_comm
    (h.third.integrable (by norm_num))
  simp only [ContinuousLinearMap.proj_apply] at e
  simp only [target,mean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [← e]
  exact (hw i).congr fun n => by simp only [avg,div_eq_inv_mul,Function.comp_apply]

theorem Study.projection (h : Study P U v) (L : (I → ℝ) →L[ℝ] ℝ) :
    TendstoInDistribution (fun n w => L (noise (mean U v) (fun _ => target P U v) n w))
      atTop id (fun _ => P) (gaussianReal 0 (spread P U v L)) := by
  have law := Influence.oracleATELimit P U h.indep h.ident (L ∘ v)
    (L.continuous.measurable.comp h.feature) _ rfl
    ((h.third.continuousLinearMap_comp L).mono_exponent (by norm_num))
  apply law.congr _ EventuallyEq.rfl
  intro n
  filter_upwards with w
  simp only [noise,mean,target,map_smul,map_sub,map_sum,smul_eq_mul,Function.comp_apply,
    L.integral_comp_comm (h.third.integrable (by norm_num))]
  by_cases hn : n = 0
  · simp [hn]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem Study.delta (h : Study P U v) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (target P U v)) :
    TendstoInDistribution (fun (n : ℕ) w => Real.sqrt n * (F (mean U v n w) - F (target P U v)))
      atTop id (fun _ => P) (gaussianReal 0 (spread P U v D)) := by
  have proj : Projected P (mean U v) (fun _ => target P U v) :=
    ⟨h.toSeeds.meanMeas h.feature,fun i => ⟨_,h.projection (ContinuousLinearMap.proj i)⟩⟩
  exact proj.delta tendsto_const_nhds (h.projection D) mf df

def resample (R : ℕ → ℕ → Ω → ℕ) (U : ℕ → Ω → S) (v : S → I → ℝ)
    (w : Ω) (n : ℕ) (z : Ω) :=
  (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, v (U (R n i z) w)

omit [IsProbabilityMeasure P] in
theorem Study.resampleMeas (h : Study P U v) (r : Indices P R) (n : ℕ) :
    Measurable (fun z : Ω × Ω => resample R U v z.1 n z.2) := by
  refine (Finset.measurable_fun_sum (Finset.range n) (f := fun i (z : Ω × Ω) =>
    v (U (R n i z.2) z.1)) ?_).const_smul (n:ℝ)⁻¹
  intro i _
  have m : Measurable (fun p : Ω × ℕ => v (U p.2 p.1)) :=
    measurable_from_prod_countable_left fun j => h.feature.comp (h.meas j)
  exact m.comp (measurable_fst.prodMk (((r.seeds n).meas i).comp measurable_snd))

theorem Study.replicate (h : Study P U v) (r : Indices P R) (L : (I → ℝ) →L[ℝ] ℝ) :
    ∀ᵐ w ∂P, TendstoInDistribution (fun n z =>
      L (noise (resample R U v w) (fun j => mean U v j w) n z)) atTop id
      (fun _ => P) (gaussianReal 0 (spread P U v L)) := by
  filter_upwards [r.conditional h.toSeeds (L.continuous.measurable.comp h.feature)
    (h.third.continuousLinearMap_comp L)] with w law
  apply law.congr _ EventuallyEq.rfl
  intro n
  filter_upwards with z
  simp only [pivot,dev,avg,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,noise,mean,resample,map_smul,map_sub,map_sum,smul_eq_mul,Function.comp_apply]
  by_cases hn : n = 0
  · simp [hn]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

theorem Study.conditional (h : Study P U v) (r : Indices P R) (mf : Measurable F)
    (df : HasStrictFDerivAt F D (target P U v)) :
    ∀ᵐ w ∂P, TendstoInDistribution (fun (n : ℕ) z =>
      Real.sqrt n * (F (resample R U v w n z) - F (mean U v n w))) atTop id
      (fun _ => P) (gaussianReal 0 (spread P U v D)) := by
  have coord (i : I) := h.replicate r (ContinuousLinearMap.proj i)
  filter_upwards [h.law,h.replicate r D,ae_all_iff.mpr coord] with w lim law c
  have proj : Projected P (resample R U v w) (fun n => mean U v n w) :=
    ⟨fun n => (h.resampleMeas r n).comp (measurable_const.prodMk measurable_id),
      fun i => ⟨_,c i⟩⟩
  exact proj.delta lim law mf df

end
end CausalEconometrics.FrontDoor
