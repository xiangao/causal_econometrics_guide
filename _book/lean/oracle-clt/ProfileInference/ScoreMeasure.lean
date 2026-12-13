import ProfileInference.ScoreVariance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.QMLInference
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]
variable {F : Score I J} {c : Vec J → ℝ} {θ : Vec J} {μ : Vec I}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Vec I} {b : ℕ → Ω → Vec J}

theorem Regular.measIF (h : Regular F c θ μ) :
    Measurable (fun x : (Vec J × Vec I) × Vec I => influence F c x.1.1 x.1.2 x.2) := by
  let D := {x : (Vec J × Vec I) × Vec I | (bread F x.1.1 x.1.2).IsInvertible}
  have op : IsOpen D := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    ((breadContinuous h.smooth).comp continuous_fst)
  apply measurable_of_restrict_of_restrict_compl op.measurableSet
  · apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have rank : (bread F x.val.1.1 x.val.1.2).IsInvertible := x.property
    have hb : Continuous (fun z : D => bread F z.val.1.1 z.val.1.2) :=
      (breadContinuous h.smooth).comp continuous_subtype_val.fst
    have inv := (rank.contDiffAt_map_inverse (n := 1)).continuousAt.comp (f := fun z : D => bread F z.val.1.1 z.val.1.2) (x := x)
      (hb.continuousAt (x := x))
    have hc := (h.target.continuous_fderiv one_ne_zero).comp
      (continuous_subtype_val (p := (· ∈ D))).fst.fst
    have hf := h.smooth.continuous.comp (continuous_subtype_val (p := (· ∈ D))).fst.fst
    have ht := (((hc.continuousAt.clm_comp inv).clm_comp hf.continuousAt).neg).clm_apply
      continuous_subtype_val.snd.continuousAt
    exact ht
  · have eq : Dᶜ.domRestrict (fun x => influence F c x.1.1 x.1.2 x.2) = fun _ => 0 := by
      ext x
      have nr : ¬(bread F x.val.1.1 x.val.1.2).IsInvertible := x.property
      simp [Set.domRestrict,influence,sensitivity,ContinuousLinearMap.inverse_of_not_isInvertible nr]
    rw [eq]
    exact measurable_const

omit [IsProbabilityMeasure P] in
theorem Regular.measEstimate (h : Regular F c θ μ) (s : Sample P X μ)
    (f : Fit P X F θ b) (n : ℕ) : Measurable (estimate X F c b n) := by
  have m (i) := h.measIF.comp (((f.meas n).prodMk (s.measAvg n)).prodMk (s.meas i))
  exact (Finset.measurable_fun_sum (range n) fun i _ => (m i).pow_const 2).div_const _

end
end CausalEconometrics.QMLInference
