import ProfileInference.JointContrast

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
open Influence
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}
variable {X : Z → ℝ} {T : ℕ → Ω → ℝ} {F : ℕ → ℕ → Ω → ℝ} {θ : ℝ}

omit [IsProbabilityMeasure μ] in
/-- Population variance and normal limit for a projection, including
projections with variance zero. -/
theorem Expansion.limit (h : Expansion P μ U X T F θ) (s : Sample P μ U) :
    TendstoInMeasure P (fun n t => scoreSpread n (fun i => F n i t))
      atTop (fun _ => Var[X; μ]) ∧
    TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (T n t - θ)) atTop id (fun _ => P)
      (gaussianReal 0 (Var[X; μ]).toNNReal) := by
  have law := ((s.law 0).identDistrib HasLaw.id).comp h.mx
  have ind := s.ind.comp (fun _ => X) (fun _ => h.mx)
  have ident (i) := ((s.law i).identDistrib (s.law 0)).comp h.mx
  have moment : MemLp (X ∘ U 0) 2 P := law.memLp_iff.mpr h.moment
  have var : Var[X ∘ U 0; P] = Var[X; μ] := law.variance_eq
  have mean : ∫ t, (X ∘ U 0) t ∂P = 0 := law.integral_eq.trans h.center
  constructor
  · rw [← var]
    exact scoreSpreadLimit P _ moment (fun _ _ ne => ind.indepFun ne)
      ident F (fun n i => (h.mf n i).aemeasurable) h.rows
  · have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i => X ∘ U i)
      HasLaw.id moment ind ident
    rw [mean,var] at clt
    have mt := h.mt
    apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ clt _
      (fun n => by fun_prop)
    refine TendstoInMeasure.congr (fun n => Eventually.of_forall fun t => ?_) (by rfl) h.linear
    by_cases hn : n = 0
    · simp [hn,linearError]
    have hp : (0:ℝ) < n := by positivity
    simp only [Pi.sub_apply,Function.comp_apply,linearError,scoreMean,mul_zero,sub_zero]
    field_simp
    rw [Real.sq_sqrt hp.le]
    ring

omit [IsProbabilityMeasure μ] in
theorem Expansion.wald (h : Expansion P μ U X T F θ) (s : Sample P μ U)
    (σ : NNReal) (pos : 0 < (σ:ℝ)) (var : Var[X; μ] = (σ:ℝ)^2) (z : ℝ) (hz : 0 ≤ z) :
    WaldLimits P T (fun n t => scoreSE n (fun i => F n i t)) θ σ z := by
  obtain ⟨spread,clt⟩ := h.limit s
  rw [var] at spread
  rw [var,Real.toNNReal_pow pos.le,Real.toNNReal_coe] at clt
  have mf := h.mf
  exact Bootstrap.waldOfLimit σ pos (fun n => by dsimp [scoreSpread,scoreMean]; fun_prop)
    spread clt z hz

end
end CausalEconometrics.ATT
