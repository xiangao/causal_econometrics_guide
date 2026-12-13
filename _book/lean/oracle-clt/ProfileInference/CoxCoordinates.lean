import ProfileInference.CoxCover

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence
namespace Design
variable {J Z : Type} [Fintype J] (D : Design Z J) (z : ℕ → Z)
  {r : ℕ → ℝ} {n i : ℕ}

def component (r : ℕ → ℝ) (n i : ℕ) (b : J → ℝ) (j : J) :=
  if D.event (z i) then D.x (z i) j -
    center n (D.weight z r i b) (fun k => D.x (z k) j) else 0

def scores (r : ℕ → ℝ) (n : ℕ) (b : J → ℝ) (j : J) :=
  scoreMean n (fun i => D.component z r n i b j)

theorem byRow (r : ℕ → ℝ) (n i : ℕ) (b d : J → ℝ) :
    D.slope z r n i b d = lin (D.component z r n i b) d := by
  unfold slope component lin
  split
  · simp only [sub_mul,sum_sub_distrib]
    congr 1
    unfold center moment total
    simp only [mul_sum,div_mul_eq_mul_div,sum_mul,← sum_div,mul_assoc]
    rw [sum_comm]
  simp

theorem components (r : ℕ → ℝ) (n : ℕ) (b d : J → ℝ) :
    D.gradient z r n b d = lin (D.scores z r n b) d := by
  simp only [gradient,scoreMean,byRow,lin,scores,div_mul_eq_mul_div,sum_mul,← sum_div]
  rw [sum_comm]

theorem criterion (r : ℕ → ℝ) (n : ℕ) (b c : J → ℝ) :
    D.gradient z r n c (b-c) ≤ size (D.scores z r n c)*dist c b := by
  rw [components,dist_comm]
  have p := lip (D.scores z r n c) c b
  rw [← delta] at p
  exact (le_abs_self _).trans p

end Design

end
end CausalEconometrics.Cox
