import ProfileInference.RedrawCovariance

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula
variable {K : Type} [Fintype K]

def load (H : K → K → ℝ) (r : K → ℝ) (j : K) := ∑ i, H i j * r i

theorem transpose (H : K → K → ℝ) (r d : K → ℝ) (π : Equiv.Perm K) :
    ∑ i, r i * (score (H i) d π - (∑ j, H i j)*avg d) = score (load H r) (net d) π := by
  simp_rw [← exposure]
  simp only [score,load,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem control (H : K → K → ℝ) (r d : K → ℝ) (π : Equiv.Perm K)
    (h : ∑ i, r i * (∑ j, H i j) = 0) :
    ∑ i, r i * score (H i) d π = score (load H r) (net d) π := by
  rw [← transpose]
  simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,h,zero_mul,sub_zero]

/-- Three equally likely assignments at the end of Chapter 16.
All pupil counts are in thousands. -/
def town : Fin 3 → ℝ := fun _ => 2/5
def rural : Fin 3 → ℝ := ![0,0,2/5]
def participation (N x : ℝ) := 3/100*x - 2/100*N
def mix (a b : Fin 3 → ℝ) (i : Bool × Fin 3) : ℝ :=
  if i.1 then a i.2 else b i.2

theorem exampleMeans :
    avg town = 2/5 ∧ avg rural = 2/15 ∧
      weight town town = 0 ∧ weight rural rural = 8/225 := by
  norm_num [weight,avg,Fin.sum_univ_three,town,rural]

theorem pooled :
    let x := mix town rural
    let y := mix (participation (6/5) ∘ town) (participation (2/5) ∘ rural)
    let z := mix (net town) (net rural)
    weight x x ≠ 0 ∧ weight x y / weight x x = 0 ∧
      weight z x ≠ 0 ∧ weight z y / weight z x = 3/100 ∧
      (y (true,0)-y (false,0))/(x (true,0)-x (false,0)) = -1/100 := by
  norm_num [weight,avg,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_three,
    mix,net,participation,town,rural]

end
end CausalEconometrics.Redraw
