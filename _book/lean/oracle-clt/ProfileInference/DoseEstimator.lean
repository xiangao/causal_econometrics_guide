import ProfileInference.DoseBinLimit

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ξ : Type} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {L : Measure Record} {X : ℕ → Ξ → Record}
variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : Study Ω}

def estimate (X : ℕ → Ξ → Record) (d : ℝ) (r : ℕ → ℝ) (n : ℕ) (ω : Ξ) :=
  bin X (window d (r n)) n ω - bin X {0} n ω

/-- The expected cell count must diverge. The conditional second moment
of the observed change is bounded along the chosen windows. -/
structure Bandwidth (L : Measure Record) (d : ℝ) (r : ℕ → ℝ) : Prop where
  shrink : Tendsto r atTop (𝓝[>] 0)
  count : Tendsto (fun n : ℕ => n * freq L (window d (r n))) atTop atTop
  localBound : ∃ C : ℝ, ∀ᶠ n in atTop,
    second L (window d (r n)) ≤ C * freq L (window d (r n))

variable {d a : ℝ} {r : ℕ → ℝ}

theorem Sample.limit [IsFiniteMeasure L] (s : Sample P L X) (lp : MemLp diff 2 L)
    (hz : 0 < freq L {0}) (bw : Bandwidth L d r)
    (lim : Tendsto (smoothGap L d) (𝓝[>] 0) (𝓝 a)) :
    TendstoInMeasure P (estimate X d r) atTop (fun _ => a) := by
  obtain ⟨_,bound⟩ := bw.localBound
  have m : Tendsto (fun n => localMean L (window d (r n))) atTop (𝓝 (a + control L)) := by
    simpa only [Function.comp_def,smoothGap,gap,sub_add_cancel] using!
      (lim.comp bw.shrink).add_const (control L)
  have top := s.binLimit lp (fun n => measurableWindow d (r n)) bw.count bound m
  have zero := s.fixed lp (measurableSet_singleton _) hz
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((s.measBin (measurableWindow _ _) n).sub
      (s.measBin (measurableSet_singleton _) n)).aestronglyMeasurable)).mpr
  intro k hk
  obtain ⟨j,hj,ae⟩ := (top.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨l,hl,az⟩ := (zero.comp (hk.comp hj).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨j ∘ l,hj.comp hl,?_⟩
  filter_upwards [ae,az] with ω h g
  have e := (h.comp hl.tendsto_atTop).sub g
  rw [show a + control L - localMean L {0} = a from add_sub_cancel_right _ _] at e
  exact e

theorem Study.Regular.estimateOwn (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    (sample : Sample P (M.law μ) X) (lp : MemLp diff 2 (M.law μ))
    (bw : Bandwidth (M.law μ) d r) (hd : Reached μ d) (hc : ContinuousAt M.diagonal d) :
    TendstoInMeasure P (estimate X d r) atTop (fun _ => M.diagonal d) := by
  let : IsFiniteMeasure (M.law μ) := Measure.isFiniteMeasure_map (μ ⊗ₘ M.K) M.record
  exact sample.limit lp (by rw [freq,h.marginal]; exact realPos s.atom) bw
    (h.recoverOwn s p hd hc)

theorem Study.Regular.estimateATE (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    (sp : M.strong μ) (sample : Sample P (M.law μ) X) (lp : MemLp diff 2 (M.law μ))
    (bw : Bandwidth (M.law μ) d r) (hd : Reached μ d) (hc : ContinuousAt (M.ate μ) d) :
    TendstoInMeasure P (estimate X d r) atTop (fun _ => M.ate μ d) := by
  let : IsFiniteMeasure (M.law μ) := Measure.isFiniteMeasure_map (μ ⊗ₘ M.K) M.record
  exact sample.limit lp (by rw [freq,h.marginal]; exact realPos s.atom) bw
    (h.recoverATE s p sp hd hc)

end
end CausalEconometrics.ContinuousDiD
