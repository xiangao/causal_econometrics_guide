import ProfileInference.MediationNatural

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G H : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Set Ω} {Y V : Ω → ℝ}
  {I : Type} [Fintype I] [DecidableEq I] {M N D : Ω → I} {R : I → Ω → ℝ}

/-- H includes the confounder generated after treatment. Only the mediator
assignment is adjusted for H. The treatment assignment uses G. -/
structure History (P : @Measure Ω m) (G H : MeasurableSpace Ω)
    (A B : Set Ω) (Y V : Ω → ℝ) : Prop where
  grows : G ≤ H
  sub : H ≤ m
  arm : MeasurableSet[m] A
  med : MeasurableSet[m] B
  pot : Integrable V P
  consistent : V =ᵐ[(P.restrict A).restrict B] Y
  stage1 : @exchange Ω m P G A V
  stage2 : @exchange Ω m (P.restrict A) H B V
  pos1 : ∀ᵐ x ∂P, 0 < @propensity Ω m P G A x
  pos2 : ∀ᵐ x ∂P.restrict A, 0 < @propensity Ω m (P.restrict A) H B x

def adjusted (P : @Measure Ω m) (G H : MeasurableSpace Ω) (A B : Set Ω) (Y : Ω → ℝ) :=
  (P.restrict A)[@outcome Ω m P H A B Y | G]

theorem History.identify (h : History P G H A B Y V) :
    P[V | G] =ᵐ[P] adjusted P G H A B Y := by
  have q : Measurable[H] (outcome P H A B Y) := stronglyMeasurable_condExp.measurable
  exact backward h.grows h.sub h.arm h.pot stronglyMeasurable_condExp.measurable
    (remove h.sub h.med h.pot.restrict q (condExp_congr_ae h.consistent) h.stage2 h.pos2)
    EventuallyEq.rfl h.stage1 h.pos1

/-- D is randomized from the conditional distribution of N given G.
No independence of N and the response vector is required. -/
structure Draw (P : @Measure Ω m) (G : MeasurableSpace Ω)
    (N D : Ω → I) (R : I → Ω → ℝ) : Prop where
  sets : ∀ i, MeasurableSet[m] (cat D i)
  law : ∀ i, @propensity Ω m P G (cat D i) =ᵐ[P] @propensity Ω m P G (cat N i)
  random : ∀ i, @exchange Ω m P G (cat D i) (R i)

def stochastic (P : @Measure Ω m) (G H : MeasurableSpace Ω)
    (A C : Set Ω) (M : Ω → I) (Y : Ω → ℝ) :=
  ∑ i, @propensity Ω m (P.restrict C) G (cat M i) * @adjusted Ω m P G H A (cat M i) Y

variable (s : Source P G C M N) (h : ∀ i, History P G H A (cat M i) Y (R i))
  (d : Draw P G N D R)
include s h d

theorem Draw.identify :
    P[fun x => R (D x) x | G] =ᵐ[P] stochastic P G H A C M Y := by
  have e : (fun x => R (D x) x) = ∑ j, (cat D j).indicator (R j) := by
    funext x
    simp [Finset.sum_apply,cat,Set.indicator]
    rw [sum_eq_single (D x)]
    · simp
    · intro j _ a;simp [Ne.symm a]
    · simp
  have p (i : I) : P[(cat D i).indicator (R i) | G] =ᵐ[P]
      propensity (P.restrict C) G (cat M i) * adjusted P G H A (cat M i) Y :=
    (d.random i).trans (((d.law i).trans (s.identify i)).mul (h i).identify)
  rw [e]
  apply (condExp_finsetSum (fun i _ => (h i).pot.indicator (d.sets i)) G).trans
  filter_upwards [ae_all_iff.mpr p] with x l
  simp only [stochastic,Finset.sum_apply]
  exact sum_congr rfl (fun i _ => l i)

theorem Draw.formula :
    (∫ x, stochastic P G H A C M Y x ∂P) = ∫ x, R (D x) x ∂P :=
  (integral_congr_ae (d.identify s h).symm).trans (integral_condExp s.sub)

end
end CausalEconometrics.Mediation
