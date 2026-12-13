import ProfileInference.MediationOverlap

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open GFormula
variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {Y V : Ω → ℝ}

theorem assignment [StandardBorelSpace Ω] (g : G ≤ m)
    (a : MeasurableSet A) (b : MeasurableSet B) (y : Integrable Y P)
    (v : Integrable V P) (mv : Measurable V)
    (e : V =ᵐ[(P.restrict A).restrict B] Y)
    (arm : CondIndepFun G g (flag A) V P)
    (med : CondIndepFun G g (flag B) V (P.restrict A))
    (p : ∀ᵐ x ∂P, 0 < propensity P G A x)
    (l : ∀ᵐ x ∂P.restrict A, 0 < propensity (P.restrict A) G B x) :
    Cell P G A B Y V :=
  ⟨g,a,b,y,v,e,ofIndependent g a mv v arm,ofIndependent g b mv v.restrict med,p,l⟩

open Cox
namespace Logistic
variable {J : Type} [Fintype J] {X : Ω → J → ℝ} {b : J → ℝ}

/-- The conditional regression in a correctly specified logistic model
implies the population score equations. The fit may use a larger history
than the prediction made under an intervention. -/
theorem scoreZero (sub : G ≤ m) (mx : ∀ j, Measurable[G] (fun x => X x j))
    (iy : Integrable Y P) (spec : P[Y | G] =ᵐ[P] predict X b)
    (ir : ∀ j, Integrable (row X Y b j) P) (j : J) :
    (∫ z, row X Y b j z ∂P) = 0 := by
  have q := prediction mx
  have u := (q.regular (P := P) sub b).integrable
  have r := condExp_sub u iy G
  rw [condExp_of_stronglyMeasurable sub (q.meas b).stronglyMeasurable u] at r
  have e : P[predict X b - Y | G] =ᵐ[P] 0 := by
    filter_upwards [r,spec] with x a c
    rw [a,Pi.sub_apply,c,sub_self];rfl
  have i : Integrable ((predict X b - Y) * fun x => X x j) P := ir j
  have h := condExp_mul_of_stronglyMeasurable_right (mx j).stronglyMeasurable i (u.sub iy)
  rw [← integral_condExp sub]
  apply integral_eq_zero_of_ae
  exact h.trans (by simpa using e.mul (EventuallyEq.rfl (f := fun x => X x j)))

end Logistic

end
end CausalEconometrics.Mediation
