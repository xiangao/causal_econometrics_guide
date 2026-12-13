import ProfileInference.Refit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℕ}

def repeated (P : Measure Ω) (B : ℕ) := P.prod (Measure.pi (fun _ : Fin B => P))

instance repeatedProb (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ) :
    IsProbabilityMeasure (repeated P B) := by unfold repeated; infer_instance

/-- The first coordinate generates the study. Each remaining coordinate
provides independent random inputs for one full resample. -/
theorem independentRefits (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ)
    {T : ℕ → Ω → ℝ} {R : ℕ → Ω → Ω → ℝ} (mt : ∀ n, Measurable (T n))
    (mr : ∀ n, Measurable (Function.uncurry (R n))) :
    Resampling (repeated P B) (fun n z => P.map (R n z.1)) (fun n z => T n z.1)
      (fun n z i => R n z.1 (z.2 i)) := by
  intro n E me D md
  let M := Measure.pi (fun _ : Fin B => P)
  let S := {z : Ω × (Fin B → Ω) | T n z.1 ∈ E ∧ ∀ i, R n z.1 (z.2 i) ∈ D i}
  have ms : MeasurableSet S := by
    unfold S
    rw [ofPred_and]
    apply MeasurableSet.inter (me.preimage ((mt n).comp measurable_fst))
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => (md i).preimage ((mr n).comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd)))
  have int : Integrable (S.indicator (1 : Ω × (Fin B → Ω) → ℝ)) (P.prod M) :=
    (integrable_const _).indicator ms
  have m (ω : Ω) : Measurable (R n ω) := (mr n).comp (measurable_const.prodMk measurable_id)
  let f := fun ω => (T n ⁻¹' E).indicator (fun _ => (1:ℝ)) ω * ∏ i, (P.map (R n ω)).real (D i)
  have per (ω : Ω) : (∫ x, S.indicator (1 : Ω × (Fin B → Ω) → ℝ) (ω,x) ∂M) = f ω := by
    let A := fun i => R n ω ⁻¹' D i
    have ma : MeasurableSet (univ.pi A) := MeasurableSet.univ_pi fun i => (md i).preimage (m ω)
    by_cases he : T n ω ∈ E
    · have eq (x) : S.indicator (1 : Ω × (Fin B → Ω) → ℝ) (ω,x) =
          (univ.pi A).indicator 1 x := by
        by_cases hx : ∀ i, R n ω (x i) ∈ D i
        · rw [indicator_of_mem (show (ω,x) ∈ S from ⟨he,hx⟩),indicator_of_mem
            (show x ∈ univ.pi A from fun i _ => hx i)]
          rfl
        · rw [indicator_of_notMem (show (ω,x) ∉ S from fun hs => hx hs.2),
            indicator_of_notMem (show x ∉ univ.pi A from fun a => hx (fun i => a i (mem_univ _)))]
      simp_rw [eq]
      rw [integral_indicator_one ma]
      simp only [f,M,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod,
        indicator_of_mem (show ω ∈ T n ⁻¹' E from he),one_mul]
      exact Finset.prod_congr rfl fun i _ => by rw [Measure.map_apply (m ω) (md i)]
    · simp [S,indicator,he,f]
  have mf : Measurable f := by
    refine Measurable.mul (measurable_const.indicator (me.preimage (mt n)))
      (Finset.measurable_fun_prod (f := fun i ω => (P.map (R n ω)).real (D i)) Finset.univ ?_)
    intro i _
    simp only [measureReal_def,Measure.map_apply (m _) (md i)]
    exact (measurable_measure_prodMk_left (ν := P) ((mr n) (md i))).ennreal_toReal
  change (P.prod M).real S = ∫ z, f z.1 ∂P.prod M
  rw [← integral_indicator_one ms,integral_prod _ int]
  simp_rw [per]
  have eq : (P.prod M).map Prod.fst = P := measurePreserving_fst.map_eq
  exact (by rw [← integral_map measurable_fst.aemeasurable mf.aestronglyMeasurable,eq])

/-- A common study pivot and independent refits with an almost sure
conditional weak limit. The refit rule can depend on the sample size. -/
theorem repeatedLimit (B : ℕ) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {T : ℕ → Ω → ℝ} {R : ℕ → Ω → Ω → ℝ} (mt : ∀ n, Measurable (T n))
    (mr : ∀ n, Measurable (Function.uncurry (R n)))
    (base : TendstoInDistribution T atTop id (fun _ => P) μ)
    (cond : ∀ᵐ ω ∂P, TendstoInDistribution (fun n => R n ω) atTop id (fun _ => P) μ) :
    TendstoInDistribution (fun n z => (T n z.1,fun i => R n z.1 (z.2 i))) atTop id
      (fun _ => repeated P B) (reference B μ) := by
  have fst : MeasurePreserving Prod.fst (repeated P B) P := measurePreserving_fst
  have pivot : TendstoInDistribution (fun n z => T n z.1) atTop id (fun _ => repeated P B) μ := by
    refine ⟨fun n => ((mt n).comp fst.measurable).aemeasurable,aemeasurable_id,?_⟩
    apply base.tendsto.congr
    intro n
    apply Subtype.ext
    change P.map (T n) = (repeated P B).map (T n ∘ Prod.fst)
    rw [← Measure.map_map (mt n) fst.measurable,fst.map_eq]
  have m (n : ℕ) (ω : Ω) : Measurable (R n ω) :=
    (mr n).comp (measurable_const.prodMk measurable_id)
  have con : Consistent (repeated P B) (fun n z => P.map (R n z.1)) μ := by
    have meas (n) (A : Set ℝ) (ma : MeasurableSet A) :
        Measurable (fun z : Ω × (Fin B → Ω) => (P.map (R n z.1)).real A) := by
      simp only [measureReal_def,Measure.map_apply (m _ _) ma]
      exact (measurable_measure_prodMk_left (ν := P) (mr n ma)).ennreal_toReal.comp fst.measurable
    refine ⟨fun n z => (Measure.isProbabilityMeasure_map_iff (m n z.1).aemeasurable).mpr
      inferInstance,meas,?_⟩
    intro A ma null
    apply tendstoInMeasure_of_tendsto_ae (fun n => (meas n A ma).aestronglyMeasurable)
    filter_upwards [fst.quasiMeasurePreserving.ae cond] with z law
    have bd : μ.map id (frontier A) = 0 := by rwa [Measure.map_id]
    have cv := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' law.tendsto bd
    change Tendsto _ _ (𝓝 (μ.map id A)) at cv
    rw [Measure.map_id] at cv
    exact (ENNReal.tendsto_toReal (measure_ne_top μ A)).comp cv
  have joint := independentRefits P B mt mr
  apply jointLimit (Y := fun n (z : Ω × (Fin B → Ω)) i => R n z.1 (z.2 i)) _ _ pivot con joint
  · exact fun n => (mt n).comp fst.measurable
  · intro n
    apply Measurable.of_eval
    intro i
    have ev : Measurable (fun z : Ω × (Fin B → Ω) => (z.1,z.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    change Measurable ((Function.uncurry (R n)) ∘ (fun z : Ω × (Fin B → Ω) => (z.1,z.2 i)))
    exact (mr n).comp ev

variable [Fintype I] [LinearOrder I] [LocallyFiniteOrderBot I]
    {U : ℕ → Ω → ℝ} {p : I → ℝ} {F : (I → ℝ) → ℝ} {D : (I → ℝ) →L[ℝ] ℝ}

def samples (B : ℕ) (U : ℕ → Ω → ℝ) (p : I → ℝ) (F : (I → ℝ) → ℝ)
    (n : ℕ) (z : Ω × (Fin B → Ω)) (i : Fin B) :=
  F (table U (table U p n z.1) n (z.2 i))

theorem UniformSeeds.experiment (h : UniformSeeds P U) (B : ℕ) (hp : Weights p)
    (mf : Measurable F) (df : HasStrictFDerivAt F D p) :
    BootstrapLaw (repeated P B) (gaussianReal 0 (spread P U (category p) D)) root (F p)
      (fun n z => fitted U p F n z.1) (samples B U p F) := by
  let T := fun n ω => root n * (F p - fitted U p F n ω)
  let R := fun n ω => refit U F n (table U p n ω)
  have mt (n) : Measurable (T n) :=
    measurable_const.mul (measurable_const.sub (mf.comp (h.tableMeas p n)))
  have mr (n) : Measurable (Function.uncurry (R n)) := by
    have m : Measurable (fun z : Ω × Ω => table U p n z.1) := (h.tableMeas p n).comp measurable_fst
    have ms : Measurable (fun z : Ω × Ω => table U (table U p n z.1) n z.2) :=
      (Finset.measurable_fun_sum (Finset.range n) fun i _ =>
        categoryMeas m ((h.meas i).comp measurable_snd)).const_smul (n:ℝ)⁻¹
    exact measurable_const.mul ((mf.comp ms).sub (mf.comp m))
  apply repeatedLimit B mt mr (h.pivot hp mf df)
  filter_upwards [h.valid hp,h.law hp] with ω hw lim
  exact h.refitLimit hp mf df hw lim

end
end CausalEconometrics.Bootstrap
