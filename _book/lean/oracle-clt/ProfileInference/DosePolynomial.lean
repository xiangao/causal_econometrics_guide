import ProfileInference.DoseUniform

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

namespace Example

/-- Half untreated, half uniform from 1 to 2. Every member of the family
has post outcome g at chosen dose g and a zero baseline. -/
def gain (a b : ℝ) : Surface := fun d g =>
  d + a*d*(g-d) + b*d*(g-d)*(1/12 + (d-3/2)*(g-3/2))

def model (a b : ℝ) := surface (gain a b)

theorem noTrend (a b g : ℝ) : gain a b 0 g = 0 := by simp [gain]
theorem ownDose (a b g : ℝ) : gain a b g g = g := by simp [gain]

theorem reg (a b : ℝ) : (model a b).Regular mix := by
  apply surfaceRegular
  · simp only [ownDose]; exact measurable_id
  · apply continuousInt; unfold gain; fun_prop
  · intro d; apply continuousInt; unfold gain; fun_prop

theorem pt (a b : ℝ) : (model a b).parallel mix := surfacePT (noTrend a b)

theorem sameLaw (a b c e : ℝ) : (model a b).law mix = (model c e).law mix :=
  surfaceLaw (Eventually.of_forall fun g => by rw [ownDose,ownDose])

theorem diag (a b : ℝ) : (model a b).diagonal = fun g => g := by
  ext g
  rw [Study.diagonal,model,surfaceGain,noTrend,ownDose,sub_zero]

def primitive (a b d g : ℝ) :=
  (d + a*d*(3/2-d) - b*d*(d-3/2)/12) * (g-3/2) +
  (a*d + b*d*(1/12-(d-3/2)^2))/2 * (g-3/2)^2 +
  (b*d*(d-3/2)/3) * (g-3/2)^3

theorem antideriv (a b d g : ℝ) :
    HasDerivAt (primitive a b d) (gain a b d g) g := by
  have h := (hasDerivAt_id' g).sub_const (3/2 : ℝ)
  have p := ((h.const_mul (d + a*d*(3/2-d) - b*d*(d-3/2)/12)).add
    ((h.pow 2).const_mul ((a*d + b*d*(1/12-(d-3/2)^2))/2))).add
    ((h.pow 3).const_mul (b*d*(d-3/2)/3))
  convert p using 1
  · rfl
  unfold gain
  norm_num
  ring

theorem mean (a b d : ℝ) : treated mix (gain a b d) = d + a*d*(3/2-d) := by
  have c : Continuous (gain a b d) := by unfold gain; fun_prop
  rw [integrate,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun g _ => antideriv a b d g) (c.intervalIntegrable _ _)]
  unfold primitive
  ring

theorem response (a b : ℝ) : (model a b).ate mix = fun d => d + a*d*(3/2-d) := by
  ext d
  rw [model,surfaceATE _ _ (noTrend a b),mean]

theorem strong (b : ℝ) : (model 0 b).strong mix := by
  filter_upwards with d
  rw [model,surfaceOwn,ownDose,surfacePath,mean]
  ring

end Example

end
end CausalEconometrics.ContinuousDiD
