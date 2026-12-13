import ProfileInference.LTMLEDerivative

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency

def first (h : History) : Start := (h.1.1,h.2.1)
def initial (z : Record) := (1/2)*early z.1

theorem earlyMix (f : Start → ℝ) (x : Covariates) :
    mix (fun h => f (first h)*early h) x = (f (x.1,true)-f (x.1,false))*x.2 := by
  rw [group _ _ (by intro; rfl)]
  have t := pos true x.1
  have k := pos false x.1
  simp only [early,first,Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

theorem firstZero (f : Start → ℝ) (h : Test f) :
    ∫ z, f (first z.1)*initial z ∂population = 0 := by
  have i := integrableProduct (h.comp (x := first) (by unfold first; fun_prop))
    (earlyLp.integrable (by norm_num))
  simp_rw [initial,show ∀ z : Record, f (first z.1)*((1/2)*early z.1) =
    (1/2)*(f (first z.1)*early z.1) by intro; ring]
  rw [integral_const_mul,integral_fun_fst (fun h => f (first h)*early h),historyMean i,
    funext (earlyMix f),integral_prod_mul (fun x => f (x,true)-f (x,false)) (fun v => v),
    integral_id_gaussianReal]
  simp

theorem lastZero (f : History → ℝ) (_ : Test f) :
    ∫ z, f z.1*delayed z ∂population = 0 := by
  simp only [delayed,← mul_assoc]
  rw [integral_prod_mul (fun h => f h * loading h) (fun e => e),
    integral_id_gaussianReal,mul_zero]

/-- Ratios of original to tilted treatment probabilities. -/
def oneRatio (s : Record → ℝ) (t : ℝ) (p : Start) :=
  ratio (fun z : Start => before s z.1) (after s) t p

def twoRatio (s : Record → ℝ) (t : ℝ) (h : History) :=
  oneRatio s t (first h) * ratio (fun j : History => prior s (j.1,j.2.1)) (post s) t h

theorem firstStable {s : Record → ℝ} (h : Test s) : Stable (oneRatio s) :=
  stableRatio ((beforeTest h).comp measurable_fst) (afterTest h)

theorem bothStable {s : Record → ℝ} (h : Test s) : Stable (twoRatio s) :=
  ((firstStable h).pull (u := first) (by unfold first; fun_prop)).mul
    (stableRatio ((priorTest h).comp (by fun_prop)) (postTest h))

def pathEffect (s : Record → ℝ) (t : ℝ) :=
  3/2 + term population s initial (fun z => first z.1) (oneRatio s) t +
    term population s delayed Prod.fst (twoRatio s) t

theorem gradient {s : Record → ℝ} (h : Test s) :
    HasDerivAt (pathEffect s) (∫ z, s z*oracle z ∂population) 0 := by
  have i : Integrable initial population := (baselineLp.integrable (by norm_num)).const_mul _
  have j := delayedLp.integrable (by norm_num)
  have e : ∀ z, s z*oracle z = s z*initial z + s z*delayed z := fun z => mul_add _ _ _
  simp_rw [e]
  rw [integral_add (integrableProduct h i) (integrableProduct h j)]
  exact ((derivative h i (by unfold first; fun_prop) (firstStable h) firstZero).const_add
    (3/2:ℝ)).add (derivative h j measurable_fst (bothStable h) lastZero)

end
end CausalEconometrics.LTMLE
