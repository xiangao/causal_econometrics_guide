import ProfileInference.PoissonCFMean

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

open Real
def gap (a b : ℝ) := exp b - exp a - exp a*(b-a)

theorem decompose (a b : ℝ) : gap a b = exp a * (exp (b-a) - ((b-a)+1)) := by
  rw [gap,mul_sub,mul_sub,← exp_add,show a + (b-a) = b by ring]
  ring

theorem strict (a b : ℝ) : 0 ≤ gap a b ∧ (gap a b = 0 ↔ b = a) := by
  rw [decompose]
  refine ⟨mul_nonneg (exp_pos a).le (sub_nonneg.mpr (add_one_le_exp _)),?_⟩
  constructor
  · contrapose!
    intro h
    exact (mul_pos (exp_pos a) (sub_pos.mpr (add_one_lt_exp (sub_ne_zero.mpr h)))).ne'
  · rintro rfl
    simp

variable {Ω : Type} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Y I J : Ω → ℝ}

def excess (P : Measure Ω) (Y I J : Ω → ℝ) :=
  ∫ ω, exp (J ω) - exp (I ω) - Y ω*(J ω-I ω) ∂P

/-- The loss difference can be integrable even when individual criteria
have not been assumed finite. Only the observed conditional mean enters. -/
theorem population (sub : G ≤ m) (h : P[Y | G] =ᵐ[P] exp ∘ I)
    (y : Integrable Y P) (j : Integrable (exp ∘ J) P)
    (obs : Measurable[G] (J-I)) (prod : Integrable (Y*(J-I)) P) :
    0 ≤ excess P Y I J ∧ (excess P Y I J = 0 ↔ J =ᵐ[P] I) := by
  have pull : P[Y*(J-I) | G] =ᵐ[P] (exp ∘ I)*(J-I) :=
    (condExp_mul_of_stronglyMeasurable_right obs.stronglyMeasurable prod y).trans
      (h.mul (EventuallyEq.rfl))
  have i : Integrable (exp ∘ I) P := integrable_condExp.congr h
  have t : Integrable ((exp ∘ I)*(J-I)) P := integrable_condExp.congr pull
  have it : Integrable (fun ω => gap (I ω) (J ω)) P := (j.sub i).sub t
  have eq : excess P Y I J = ∫ ω, gap (I ω) (J ω) ∂P := by
    change (∫ ω, ((exp ∘ J - exp ∘ I) - Y*(J-I)) ω ∂P) =
      ∫ ω, ((exp ∘ J - exp ∘ I) - (exp ∘ I)*(J-I)) ω ∂P
    rw [integral_sub' (j.sub i) prod,integral_sub' (j.sub i) t,
      ← integral_congr_ae pull,integral_condExp sub]
  have pos : 0 ≤ᵐ[P] fun ω => gap (I ω) (J ω) :=
    Eventually.of_forall fun _ => (strict _ _).1
  rw [eq,integral_eq_zero_iff_of_nonneg_ae pos it]
  exact ⟨integral_nonneg_of_ae pos,fun e => e.mono fun _ u => (strict _ _).2.mp u,
    fun e => e.mono fun _ u => (strict _ _).2.mpr u⟩

end
end CausalEconometrics.PoissonCF
