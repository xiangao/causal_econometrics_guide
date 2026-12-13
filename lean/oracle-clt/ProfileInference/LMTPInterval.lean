import ProfileInference.LMTPTarget

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.LMTP
open ATT Influence
noncomputable section

theorem shiftSE (n : ℕ) (x : ℕ → ℝ) (c : ℝ) :
    scoreSE n (fun i => x i - c) = scoreSE n x := by
  by_cases hn : n = 0
  · simp [hn,scoreSEFormula]
  have h : (n:ℝ) ≠ 0 := by positivity
  have e : scoreMean n (fun i => x i - c) = scoreMean n x - c := by
    simp only [scoreMean,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  simp only [scoreSEFormula,e,sub_sub_sub_cancel_right]

variable {Z Ω : Type*} (A B : Arm Z Ω)

def contrast (n : ℕ) (t : Ω) := avg A.prediction n t - avg B.prediction n t
def paired (n i : ℕ) (t : Ω) := A.validation n i t - B.validation n i t
def influence (θ : ℝ) (z : Z) := (A.truth z).row - (B.truth z).row - θ

variable [MeasurableSpace Ω] [MeasurableSpace Z]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {A B} {θ : ℝ}

theorem pairedExpansion (s : Sample P μ U) (a : A.Accurate P U) (b : B.Accurate P U)
    (mx : Measurable (influence A B θ)) (lp : MemLp (influence A B θ) 2 μ)
    (center : ∫ z, influence A B θ z ∂μ = 0) :
    Expansion P μ U (influence A B θ) (contrast A B) (fun n i t => paired A B n i t - θ) θ := by
  have ma := a.pred
  have mb := b.pred
  have mp (n i) : Measurable (paired A B n i) := (a.val n i).sub (b.val n i)
  have mt (n) : Measurable (contrast A B n) := by unfold contrast avg scoreMean; fun_prop
  have mu := s.meas
  refine ⟨mx,mt,fun n i => (mp n i).sub_const _,lp,center,?_,?_⟩
  · apply pairLimit a.predError b.predError (fun n => by unfold linearError scoreMean; fun_prop)
    filter_upwards with t
    intro k _ x y
    have lim := x.sub y
    rw [sub_zero] at lim
    apply lim.congr
    intro j
    by_cases h : k j = 0
    · simp [h,linearError]
    have hp : (k j:ℝ) ≠ 0 := by positivity
    simp only [linearError,contrast,avg,influence,scoreMean,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
    ring
  · have e : (fun n i t => paired A B n i t - θ - (influence A B θ ∘ U i) t) =
        fun n i t => 1 * (A.validation n i t - (A.truth (U i t)).row) +
          (-1) * (B.validation n i t - (B.truth (U i t)).row) := by
      funext n i t
      simp only [paired,influence,Function.comp_apply]
      ring
    change MSE P (fun n i t => paired A B n i t - θ - (influence A B θ ∘ U i) t)
    rw [e]
    refine msePair a.rowError b.rowError 1 (-1) ?_
    intro n i
    rw [show (fun t => 1 * (A.validation n i t - (A.truth (U i t)).row) +
          (-1) * (B.validation n i t - (B.truth (U i t)).row)) =
        (fun t => paired A B n i t - θ - (influence A B θ ∘ U i) t) from
        (congrFun (congrFun e n) i).symm]
    exact ((mp n i).sub_const _).sub (mx.comp (mu i))

theorem pairedInterval (s : Sample P μ U) (a : A.Accurate P U) (b : B.Accurate P U)
    (mx : Measurable (influence A B θ)) (lp : MemLp (influence A B θ) 2 μ)
    (center : ∫ z, influence A B θ z ∂μ = 0) {v : ℝ} (hv : 0 < v)
    (var : Var[influence A B θ; μ] = v) (q : ℝ) (hq : 0 ≤ q) :
    WaldLimits P (contrast A B) (fun n t => scoreSE n (fun i => paired A B n i t))
      θ (Real.sqrt v) q := by
  have h := (pairedExpansion s a b mx lp center).wald s ⟨_,Real.sqrt_nonneg _⟩
    (Real.sqrt_pos.mpr hv) (var.trans (Real.sq_sqrt hv.le).symm) q hq
  simp only [shiftSE] at h
  exact h

end
end CausalEconometrics.LMTP
