import ProfileInference.BLPFit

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

omit [IsProbabilityMeasure μ] in
theorem oracle (s : Sample P μ U) {g : Z → ℝ} (mg : Measurable g)
    (lp : MemLp g 2 μ) (zero : ∫ z, g z ∂μ = 0) :
    TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * scoreMean n (fun i => g (U i t)))
      atTop id (fun _ => P) (gaussianReal 0 (Var[g; μ]).toNNReal) := by
  have z : TendstoInMeasure P (fun (_ : ℕ) (_ : Ω) => (0:ℝ)) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have e : Expansion P μ U g (fun n t => scoreMean n (fun i => g (U i t)))
      (fun _ i => g ∘ U i) 0 := by
    have mu := s.meas
    refine ⟨mg,fun n => by unfold scoreMean; fun_prop,fun _ i => mg.comp (mu i),lp,zero,?_,?_⟩
    · unfold linearError; simpa only [sub_zero,sub_self,mul_zero] using z
    · simpa [smallSquare,scoreMean] using z
  simpa only [sub_zero] using (e.limit s).2

omit [IsProbabilityMeasure μ] in
theorem remSmall (s : Sample P μ U) (a : M.Approx P U F) (j k : I)
    (design : ∀ᵐ t ∂P, Tendsto (fun n => M.bread U n t j k) atTop
      (𝓝 ((gram μ M.x)⁻¹ j k))) :
    TendstoInMeasure P (M.remainder U F j k) atTop 0 := by
  have mb := fun n => M.breadMeas s n j k
  have law := oracle s (M.mc k) (M.componentLp k) (M.normal k)
  have diff (n) := (mb n).sub (measurable_const (a := (gram μ M.x)⁻¹ j k))
  have tiny := Bootstrap.smallProduct law diff (tendstoInMeasure_of_tendsto_ae
    (fun n => (diff n).aestronglyMeasurable) (by
      filter_upwards [design] with t ht
      simpa using ht.sub_const ((gram μ M.x)⁻¹ j k)))
  apply pairLimit tiny (a.first k)
  · intro n
    have mu := s.meas
    have mf := a.meas
    have ms := M.ms
    have mx := M.mx
    have mc := M.mc
    unfold remainder fluct shift delta scoreMean
    fun_prop
  filter_upwards [design] with t ht
  intro ns top h e
  simpa only [mul_zero,add_zero] using! h.add ((ht.comp top).mul e)

theorem normalLimit (s : Sample P μ U) (a : M.Approx P U F) (j : I) :
    TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (M.coef U F j n t - M.b j))
      atTop id (fun _ => P) (gaussianReal 0 (Var[M.influence j; μ]).toNNReal) := by
  have law := oracle s (M.mi j) (M.influenceLp j) (M.center j)
  have mc := M.coefMeas s a j
  have mu := s.meas
  have mi := M.mi j
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ law _ (fun n => by fun_prop)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    simp only [Pi.sub_apply,scoreMean]
    fun_prop)).2
  intro ns mono
  have allk := fun k => M.remSmall s a j k
    ((M.designLimit s).mono fun _ h => h.2 j k)
  obtain ⟨r,hr,ae⟩ := ProfileInference.simultaneous P _ allk ns mono
  refine ⟨r,hr,?_⟩
  filter_upwards [ae,M.designLimit s] with t h d
  have z := tendsto_finsetSum Finset.univ (fun k _ => h k)
  simp only [Finset.sum_const_zero] at z
  apply z.congr'
  filter_upwards [(mono.comp hr).tendsto_atTop.eventually d.1] with l hl
  exact (M.decomposition U F _ t j hl).symm

theorem consistent (s : Sample P μ U) (a : M.Approx P U F) (j : I) :
    TendstoInMeasure P (fun n t => M.coef U F j n t - M.b j) atTop 0 :=
  PLR.rootSmall (fun n => (M.coefMeas s a j n).sub measurable_const) (M.normalLimit s a j)

end Model

end
end CausalEconometrics.BLP
