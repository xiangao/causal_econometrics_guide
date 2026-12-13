module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

open Finset Real
namespace CausalEconometrics.Mediation
noncomputable section

namespace Intervention

variable {Z M : Type} [Fintype Z] [Fintype M]

/-- Add mass e on one observation to a law scaled by 1-e.
p is the conditioning event mass and d indicates membership of the
new record. This also describes changes of conditional probabilities. -/
def shift (p d b y e : ℝ) := ((1-e)*p*b + e*d*y)/((1-e)*p + e*d)

theorem shiftZero {p : ℝ} (hp : p ≠ 0) (d b y : ℝ) : shift p d b y 0 = b := by
  simp [shift,hp]

theorem shiftDeriv {p : ℝ} (hp : p ≠ 0) (d b y : ℝ) :
    HasDerivAt (shift p d b y) (d/p*(y-b)) 0 := by
  have x := hasDerivAt_id' (0:ℝ)
  have a := (x.const_sub 1).mul_const p
  have s := ((a.mul_const b).add ((x.mul_const d).mul_const y)).div (a.add (x.mul_const d))
    (by simpa using hp)
  convert s using 1
  all_goals try rfl
  simp [Pi.add_apply]
  field_simp
  ring

variable [DecidableEq Z] [DecidableEq M]

def hit {I : Type} [DecidableEq I] (i j : I) : ℝ := if i = j then 1 else 0

theorem eventSum (q f : Z → ℝ) (s : Z) (a : ℝ) :
    (∑ z, a*(hit z s-q z)*f z) = a*(f s - ∑ z, q z * f z) := by
  simp only [mul_assoc,mul_sub,sub_mul,sum_sub_distrib,← mul_sum]
  simp [hit]

end Intervention

end
end CausalEconometrics.Mediation
