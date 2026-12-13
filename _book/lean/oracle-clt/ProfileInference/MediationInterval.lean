import ProfileInference.MediationTarget

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention
open ATT Influence Gates
open LMTP (Rows MSE)

variable {Ω O : Type} [MeasurableSpace Ω] [MeasurableSpace O]
  {P : Measure Ω} {μ : Measure O} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → O} {X : O → ℝ} {θ : ℝ} {F I : Rows Ω} {T : ℕ → Ω → ℝ}

/-- F is the augmented contrast at the fits used for estimation.
I is the initial contrast used by the package for its reported variance.
T is the targeted contrast, or exactly avg F in the one-step case. -/
structure Accuracy (P : Measure Ω) (U : ℕ → Ω → O) (X : O → ℝ)
    (F I : Rows Ω) (T : ℕ → Ω → ℝ) : Prop where
  mt : ∀ n, Measurable (T n)
  mi : ∀ n i, Measurable (I n i)
  error : Small P (fun n i t => F n i t - X (U i t))
  gap : MSE P (fun n i t => I n i t - F n i t)
  solved : TendstoInMeasure P (fun (n : ℕ) t => Real.sqrt n * (avg F n t - T n t)) atTop 0

theorem expansion (s : Sample P μ U) (mx : Measurable X)
    (lp : MemLp X 2 μ) (mean : ∫ z, X z ∂μ = θ)
    (h : Accuracy P U X F I T) :
    Expansion P μ U (fun z => X z - θ) T (fun n i t => I n i t - θ) θ := by
  have mt := h.mt
  have mi := h.mi
  have mu := s.meas
  refine ⟨mx.sub_const _,mt,fun n i => (mi n i).sub_const _,
    lp.sub (memLp_const _),?_,?_,?_⟩
  · rw [integral_sub (lp.integrable (by norm_num)) (integrable_const _),mean]
    simp
  · apply pairLimit h.error.first h.solved (fun n => by unfold linearError scoreMean; fun_prop)
    filter_upwards with t
    intro k _ x y
    have l := x.sub y
    rw [sub_zero] at l
    apply l.congr
    intro j
    by_cases a : k j = 0
    · simp [a,scale,linearError]
    have p : (k j:ℝ) ≠ 0 := by positivity
    simp only [scale,linearError,avg,scoreMean,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  · have e := LMTP.msePair h.gap h.error.second 1 1 (fun n i => by
      simp only [one_mul,sub_add_sub_cancel]
      fun_prop)
    simp only [one_mul,sub_add_sub_cancel] at e
    simp only [smallSquare,Function.comp_apply,sub_sub_sub_cancel_right]
    exact e

theorem interval (s : Sample P μ U) (mx : Measurable X)
    (lp : MemLp X 2 μ) (mean : ∫ z, X z ∂μ = θ)
    (h : Accuracy P U X F I T) {v : ℝ} (hv : 0 < v)
    (var : Var[fun z => X z - θ; μ] = v) (crit : ℝ) (hc : 0 ≤ crit) :
    WaldLimits P T (fun n t => scoreSE n (fun i => I n i t-T n t)) θ (Real.sqrt v) crit := by
  have e := (expansion s mx lp mean h).wald s ⟨_,Real.sqrt_nonneg _⟩
    (Real.sqrt_pos.mpr hv) (var.trans (Real.sq_sqrt hv.le).symm) crit hc
  simp only [LMTP.shiftSE] at e ⊢
  exact e

end Intervention

end
end CausalEconometrics.Mediation
