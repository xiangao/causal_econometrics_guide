import ProfileInference.CoxDerivative
import ProfileInference.CoxTangent

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
variable {J Z : Type} [Fintype J]

structure Design (Z J : Type) where
  x : Z → J → ℝ
  y : Z → ℝ
  event : Z → Bool

def lin (x b : J → ℝ) := ∑ j, x j*b j
def size (x : J → ℝ) := ∑ j, |x j|

theorem linear (x b d : J → ℝ) (t : ℝ) :
    lin x (b+t • d) = lin x b + t*lin x d := by
  simp only [lin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

theorem delta (x b d : J → ℝ) : lin x (d-b) = lin x d - lin x b := by
  simp [lin,mul_sub,sum_sub_distrib]

theorem lip (x b d : J → ℝ) :
    |lin x d - lin x b| ≤ size x * dist d b := by
  rw [← delta,dist_eq_norm]
  unfold lin size
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (d-b) i) (abs_nonneg _)

namespace Design
variable (D : Design Z J) (z : ℕ → Z)

/-- Assign the fractions 0, 1/d, ..., (d-1)/d to the d failures
at each time for Efron. Assign all zeros for Breslow. -/
def base (r : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if D.y (z i) ≤ D.y (z j) then
    if D.event (z j) ∧ D.y (z j) = D.y (z i) then 1-r i else 1
  else 0

def weight (r : ℕ → ℝ) (i : ℕ) (b : J → ℝ) (j : ℕ) :=
  D.base z r i j * exp (lin (D.x (z j)) b)

def denom (r : ℕ → ℝ) (n i : ℕ) (b : J → ℝ) := scoreMean n (D.weight z r i b)

def contribution (r : ℕ → ℝ) (n i : ℕ) (b : J → ℝ) :=
  if D.event (z i) then lin (D.x (z i)) b - log (D.denom z r n i b) else 0

def objective (r : ℕ → ℝ) (n : ℕ) (b : J → ℝ) :=
  scoreMean n (fun i => D.contribution z r n i b)

def Valid (r : ℕ → ℝ) (n : ℕ) := ∀ i < n, 0 ≤ r i ∧ r i < 1

variable {r : ℕ → ℝ} {n i : ℕ}

theorem nonneg (b : J → ℝ) (h : Valid r n) (a : i < n) (j : ℕ) :
    0 ≤ D.weight z r i b j := by
  apply mul_nonneg _ (exp_pos _).le
  unfold base
  split_ifs <;> linarith [(h i a).2]

theorem pos (b : J → ℝ) (h : Valid r n) (a : i < n) :
    0 < total n (D.weight z r i b) := by
  refine sum_pos' (fun j _ => D.nonneg z b h a j) ⟨i,mem_range.mpr a,?_⟩
  apply mul_pos _ (exp_pos _)
  simp only [base,le_refl,↓reduceIte]
  split <;> linarith [(h i a).2]

theorem tilt (r : ℕ → ℝ) (i : ℕ) (b d : J → ℝ) (t : ℝ) :
    D.weight z r i (b + t • d) =
      shift (D.weight z r i b) (fun j => lin (D.x (z j)) d) t := by
  ext j
  simp [weight,linear,exp_add,shift,mul_assoc]

end Design

end
end CausalEconometrics.Cox
