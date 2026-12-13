module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real
variable {Ω : Type} {E F G H : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y I e : Ω → ℝ}

/-- H contains the observed information G and the structural error.
I includes the coefficient times the first-stage residual. -/
structure Model (G H : MeasurableSpace Ω) [m : MeasurableSpace Ω] (P : Measure Ω) (Y I e : Ω → ℝ) : Prop where
  nested : G ≤ H
  sub : H ≤ m
  obs : Measurable[G] I
  outcome : Integrable Y P
  moment : Integrable (exp ∘ e) P
  full : P[Y | H] =ᵐ[P] fun ω => exp (I ω + e ω)

variable (M : Model G H P Y I e)
include M

theorem factor : P[Y | G] =ᵐ[P] (exp ∘ I) * P[exp ∘ e | G] := by
  have t : P[Y | H] =ᵐ[P] (exp ∘ I) * (exp ∘ e) := by
    filter_upwards [M.full] with ω h
    exact h.trans (exp_add _ _)
  refine (condExp_condExp_of_le (μ := P) (f := Y) M.nested M.sub).symm.trans
    ((condExp_congr_ae t).trans ?_)
  exact condExp_mul_of_stronglyMeasurable_left
    (measurable_exp.comp M.obs).stronglyMeasurable (integrable_condExp.congr t) M.moment

theorem correction (k : Ω → ℝ) :
    P[Y | G] =ᵐ[P] (fun ω => exp (I ω + k ω)) ↔
      P[exp ∘ e | G] =ᵐ[P] exp ∘ k := by
  constructor
  · intro h
    filter_upwards [factor M,h] with ω a b
    rw [a,Pi.mul_apply,exp_add] at b
    exact mul_left_cancel₀ (exp_pos _).ne' b
  · intro h
    filter_upwards [factor M,h] with ω a b
    rw [a,Pi.mul_apply,b,exp_add]
    rfl

theorem normalized :
    P[Y | G] =ᵐ[P] exp ∘ I ↔ P[exp ∘ e | G] =ᵐ[P] fun _ => 1 := by
  simpa [Function.comp_def] using correction M (fun _ => 0)

theorem independent (sub : E ≤ m)
    (me : Measurable[E] e) (ind : Indep E G P) (norm : (∫ ω, exp (e ω) ∂P) = 1) :
    P[Y | G] =ᵐ[P] exp ∘ I := by
  apply (normalized M).mpr
  exact (condExp_indep_eq sub (M.nested.trans M.sub)
    (measurable_exp.comp me).stronglyMeasurable ind).trans
    (Eventually.of_forall fun _ => norm)

theorem smaller (sub : F ≤ G) (obs : Measurable[F] I)
    (h : P[exp ∘ e | G] =ᵐ[P] fun _ => 1) :
    P[Y | F] =ᵐ[P] exp ∘ I := by
  have t := (normalized M).mpr h
  have g := M.nested.trans M.sub
  refine (condExp_condExp_of_le (μ := P) (f := Y) sub g).symm.trans ((condExp_congr_ae t).trans ?_)
  rw [condExp_of_stronglyMeasurable (sub.trans g)
    (measurable_exp.comp obs).stronglyMeasurable (integrable_condExp.congr t)]

end
end CausalEconometrics.PoissonCF
