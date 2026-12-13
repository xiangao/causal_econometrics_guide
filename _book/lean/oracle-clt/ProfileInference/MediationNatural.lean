import ProfileInference.MediationControlled

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}
  {C : Set Ω} {I : Type} [Fintype I] [DecidableEq I]
  {M N : Ω → I} {R : I → Ω → ℝ}

def cat (M : Ω → I) (i : I) := {x | M x = i}
def flag (s : Set Ω) := s.indicator (fun _ => (1:ℝ))

/-- C is the source arm for the mediator, which can differ from
the arm A used to evaluate the outcome. N is the mediator under C. -/
structure Source (P : @Measure Ω m) (G : MeasurableSpace Ω) (C : Set Ω) (M N : Ω → I) : Prop where
  sub : G ≤ m
  arm : MeasurableSet[m] C
  seen : ∀ i, MeasurableSet[m] (cat M i)
  latent : ∀ i, MeasurableSet[m] (cat N i)
  consistent : N =ᵐ[P.restrict C] M
  exchangeable : ∀ i, @exchange Ω m P G C (flag (cat N i))
  overlap : ∀ᵐ x ∂P, 0 < @propensity Ω m P G C x

def standard (P : @Measure Ω m) (G : MeasurableSpace Ω) (A C : Set Ω) (M : Ω → I)
    (Y : Ω → ℝ) :=
  ∑ i, @propensity Ω m (P.restrict C) G (cat M i) * @outcome Ω m P G A (cat M i) Y

namespace Source
variable (s : Source P G C M N)
include s

omit [Fintype I] in
theorem identify (i : I) : propensity P G (cat N i) =ᵐ[P]
    propensity (P.restrict C) G (cat M i) := by
  apply remove s.sub s.arm ((integrable_const _).indicator (s.latent i))
    stronglyMeasurable_condExp.measurable _ (s.exchangeable i) s.overlap
  apply condExp_congr_ae
  filter_upwards [s.consistent] with x e
  simp only [cat,Set.indicator,Set.mem_ofPred_eq,e]
  by_cases p : M x = i <;> simp [p]

variable (cells : ∀ i, Cell P G A (cat M i) Y (R i))
  (cross : ∀ i, exchange P G (cat N i) (R i))
include cells cross

omit [Fintype I] in
theorem piece (i : I) :
    P[(cat N i).indicator (R i) | G] =ᵐ[P]
    propensity (P.restrict C) G (cat M i) * outcome P G A (cat M i) Y :=
  (cross i).trans ((s.identify i).mul (cells i).identify)

theorem nested :
    P[fun x => R (N x) x | G] =ᵐ[P] standard P G A C M Y := by
  have i (j : I) (_ : j ∈ univ) := (cells j).pot.indicator (s.latent j)
  have e : (fun x => R (N x) x) = ∑ j, (cat N j).indicator (R j) := by
    funext x
    simp [Finset.sum_apply,cat,Set.indicator]
    rw [sum_eq_single (N x)]
    · simp
    · intro j _ a;simp [Ne.symm a]
    · simp
  rw [e]
  apply (condExp_finsetSum i G).trans
  filter_upwards [ae_all_iff.mpr (s.piece cells cross)] with x l
  simp only [standard,Finset.sum_apply]
  exact sum_congr rfl (fun j _ => l j)

theorem formula :
    (∫ x, standard P G A C M Y x ∂P) = ∫ x, R (N x) x ∂P :=
  (integral_congr_ae (s.nested cells cross).symm).trans (integral_condExp s.sub)

end Source

end
end CausalEconometrics.Mediation
