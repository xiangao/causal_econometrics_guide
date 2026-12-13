import ProfileInference.GFormulaExchange

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}

/-- A and B are the events that the subject receives the specified treatment
and mediator levels. The second exchangeability condition is within arm A. -/
structure Cell (P : @Measure Ω m) (G : MeasurableSpace Ω) (A B : Set Ω) (Y V : Ω → ℝ) : Prop where
  sub : G ≤ m
  arm : MeasurableSet[m] A
  med : MeasurableSet[m] B
  obs : Integrable Y P
  pot : Integrable V P
  consistent : V =ᵐ[(P.restrict A).restrict B] Y
  stage1 : @exchange Ω m P G A V
  stage2 : @exchange Ω m (P.restrict A) G B V
  pos1 : ∀ᵐ x ∂P, 0 < @propensity Ω m P G A x
  pos2 : ∀ᵐ x ∂P.restrict A, 0 < @propensity Ω m (P.restrict A) G B x

def outcome (P : @Measure Ω m) (G : MeasurableSpace Ω) (A B : Set Ω) (Y : Ω → ℝ) :=
  ((P.restrict A).restrict B)[Y | G]

def joint (P : @Measure Ω m) (G : MeasurableSpace Ω) (A B : Set Ω) :=
  @propensity Ω m P G A * @propensity Ω m (P.restrict A) G B

namespace Cell
variable (h : Cell P G A B Y V)
include h

theorem identify : P[V | G] =ᵐ[P] outcome P G A B Y := by
  have q : Measurable[G] (outcome P G A B Y) := stronglyMeasurable_condExp.measurable
  apply remove h.sub h.arm h.pot q _ h.stage1 h.pos1
  exact remove h.sub h.med h.pot.restrict q (condExp_congr_ae h.consistent) h.stage2 h.pos2

theorem standardize : (∫ x, outcome P G A B Y x ∂P) = ∫ x, V x ∂P :=
  (integral_congr_ae h.identify.symm).trans (integral_condExp h.sub)

theorem mass : @propensity Ω m P G (A ∩ B) =ᵐ[P] joint P G A B := by
  have e := selected (P := P) h.sub h.arm
    ((integrable_const (1:ℝ)).indicator h.med)
    (Q := @propensity Ω m (P.restrict A) G B) stronglyMeasurable_condExp.measurable
    EventuallyEq.rfl
  simpa only [Set.indicator_indicator,propensity,joint] using e

theorem total : P[(A ∩ B).indicator Y | G] =ᵐ[P] joint P G A B * outcome P G A B Y := by
  have q : Measurable[G] (outcome P G A B Y) := stronglyMeasurable_condExp.measurable
  have e : (P.restrict (A ∩ B))[Y | G] =ᵐ[P.restrict (A ∩ B)] outcome P G A B Y := by
    unfold outcome
    rw [Measure.restrict_restrict h.med,Set.inter_comm B]
  exact (selected h.sub (h.arm.inter h.med) h.obs.restrict q e).trans (h.mass.mul EventuallyEq.rfl)

end Cell

end
end CausalEconometrics.Mediation
