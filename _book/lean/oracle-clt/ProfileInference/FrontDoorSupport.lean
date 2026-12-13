import ProfileInference.FrontDoorCells

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

open Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : ℕ → Ω → Record} {R : ℕ → ℕ → Ω → ℕ}

theorem openSupport : IsOpen {q | Support q} := by
  simp only [Support,ofPred_forall]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun m =>
    isOpen_lt continuous_const (continuous_apply (a,m,false))

/-- For almost every study path, eventually the observed cells are all
present and the conditional probability of valid refits tends to one. -/
theorem fullCells (h : Seeds P U) (r : Indices P R)
    (mom : MemLp (fun w => (U 0 w).2.2) 3 P) (pos : Support (target P U features)) (B : ℕ) :
    ∀ᵐ w ∂P, (∀ᶠ n in atTop, Support (mean U features n w)) ∧
      Tendsto (fun n => (Measure.pi (fun _ : Fin B => P)).real
        {z | ∀ i, Support (resample R U features w n (z i))}) atTop (𝓝 1) := by
  have s := featureStudy h mom
  have coord (i : Cell) := s.replicate r (ContinuousLinearMap.proj i)
  filter_upwards [s.law,ae_all_iff.mpr coord] with w lim c
  refine ⟨lim.eventually (openSupport.mem_nhds pos),?_⟩
  have proj : Projected P (resample R U features w) (fun n => mean U features n w) :=
    ⟨fun n => (s.resampleMeas r n).comp (measurable_const.prodMk measurable_id),
      fun i => ⟨_,c i⟩⟩
  let E := fun n => {z | Support (resample R U features w n z)}
  have me (n) : MeasurableSet (E n) := openSupport.measurableSet.preimage (proj.meas n)
  obtain ⟨ε,pe,ball⟩ := Metric.isOpen_iff.mp openSupport _ pos
  have small : Tendsto (fun n => P (E n)ᶜ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.mp (proj.meanLimit lim) ε pe) (fun _ => zero_le)
    intro n
    exact measure_mono fun z hz => le_of_not_gt (fun lt => hz (ball (Metric.mem_ball.mpr lt)))
  have good : Tendsto (fun n => P.real (E n)) atTop (𝓝 1) := by
    have t := (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp small
    rw [ENNReal.toReal_zero] at t
    have l := t.const_sub 1
    rw [sub_zero] at l
    apply l.congr
    intro n
    change 1 - P.real (E n)ᶜ = _
    rw [measureReal_compl (me n),probReal_univ,sub_sub_cancel]
  have all := good.pow B
  rw [one_pow] at all
  apply all.congr
  intro n
  have eq : {z : Fin B → Ω | ∀ i, Support (resample R U features w n (z i))} =
      univ.pi (fun _ => E n) := by ext; simp [E]
  rw [eq]
  simp [measureReal_def,Measure.pi_pi,ENNReal.toReal_pow]

end
end CausalEconometrics.FrontDoor
