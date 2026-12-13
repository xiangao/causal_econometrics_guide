import ProfileInference.DoseIdentification

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : Study Ω}

def window (d r : ℝ) := Metric.ball d r ∩ pos

def Reached (μ : Measure ℝ) (d : ℝ) :=
  0 < d ∧ ∀ r : ℝ, 0 < r → μ (window d r) ≠ 0

theorem measurableWindow (d r : ℝ) : MeasurableSet (window d r) :=
  measurableSet_ball.inter posMeas

theorem inPos (d r : ℝ) : window d r ⊆ pos := inter_subset_right

theorem deviation {f : ℝ → ℝ} {S : Set ℝ} {c B : ℝ}
    (hf : IntegrableOn f S μ) (hp : μ S ≠ 0)
    (hb : ∀ g ∈ S, ‖f g - c‖ ≤ B) :
    ‖(∫ g in S, f g ∂μ) / μ.real S - c‖ ≤ B := by
  have h := realPos hp
  have e : (∫ g in S, f g ∂μ) / μ.real S - c =
      (∫ g in S, f g - c ∂μ) / μ.real S := by
    rw [integral_sub hf (integrable_const c),setIntegral_const,smul_eq_mul,
      sub_div,mul_div_cancel_left₀ _ h.ne']
  rw [e,norm_div,Real.norm_of_nonneg h.le,div_le_iff₀ h]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hb

def smoothGap (L : Measure Record) (d r : ℝ) := gap L (window d r)

theorem recover {f : ℝ → ℝ} {L : Measure Record} {d : ℝ}
    (hf : IntegrableOn f pos μ) (hd : Reached μ d) (hc : ContinuousAt f d)
    (rep : ∀ r > 0, smoothGap L d r = (∫ g in window d r, f g ∂μ) / μ.real (window d r)) :
    Tendsto (smoothGap L d) (𝓝[>] 0) (𝓝 (f d)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hδ)] with r hr hrd
  rw [dist_eq_norm,rep r hr]
  refine lt_of_le_of_lt (deviation (hf.mono_set (inPos d r)) (hd.2 r hr) ?_) (half_lt_self hε)
  intro g hg
  rw [← dist_eq_norm]
  exact (he (lt_trans (Metric.mem_ball.mp hg.1) hrd)).le

theorem Study.Regular.recoverOwn (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    {d : ℝ} (hd : Reached μ d) (hc : ContinuousAt M.diagonal d) :
    Tendsto (smoothGap (M.law μ) d) (𝓝[>] 0) (𝓝 (M.diagonal d)) :=
  recover h.diagInt.integrableOn hd hc fun r hr =>
    h.groupGain s p (measurableWindow d r) (hd.2 r hr)

theorem Study.Regular.recoverATE (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    (sp : M.strong μ) {d : ℝ} (hd : Reached μ d) (hc : ContinuousAt (M.ate μ) d) :
    Tendsto (smoothGap (M.law μ) d) (𝓝[>] 0) (𝓝 (M.ate μ d)) :=
  recover (h.ateInt s p sp) hd hc fun r hr =>
    h.groupATE s p sp (measurableWindow d r) (inPos d r) (hd.2 r hr)

theorem Study.Regular.identify (h : M.Regular μ) (s : Design μ) (p : M.parallel μ)
    (sp : M.strong μ) {d : ℝ} (hd : Reached μ d)
    (hc : ContinuousAt M.diagonal d) (ha : ContinuousAt (M.ate μ) d) :
    M.diagonal d = M.ate μ d :=
  tendsto_nhds_unique (h.recoverOwn s p hd hc) (h.recoverATE s p sp hd ha)

end
end CausalEconometrics.ContinuousDiD
