import ProfileInference.FormulaCells

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula
variable {K : Type} [Fintype K] [DecidableEq K]

theorem position (f : K → ℝ) (i : K) :
    avg (fun π : Equiv.Perm K => f (π i)) = avg f := by
  have e (j : K) : avg (fun π : Equiv.Perm K => f (π i)) =
      avg (fun π : Equiv.Perm K => f (π j)) := by
    unfold avg
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π => by
      change f (π i) = f (π (Equiv.swap i j j))
      rw [Equiv.swap_apply_right]
  have : Nonempty K := ⟨i⟩
  rw [show avg f = (∑ k, f k) / Fintype.card K from rfl,eq_div_iff (by positivity),
    mul_comm,← card_univ,← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ j, avg (fun π : Equiv.Perm K => f (π j)) := sum_congr rfl fun j _ => e j
    _ = _ := by
      rw [← total (fun j (π : Equiv.Perm K) => f (π j))]
      simp only [Equiv.sum_comp]
      simp [avg,Fintype.card_ne_zero]

def product (v : K → ℝ) (i j : K) :=
  avg fun π : Equiv.Perm K => v (π i) * v (π j)

theorem diagonal (v : K → ℝ) (i : K) :
    product v i i = avg (fun k => v k ^ 2) := by
  simp only [sq]
  exact position (fun k => v k*v k) i

theorem exchange (v : K → ℝ) {i j k : K} (hj : j ≠ i) (hk : k ≠ i) :
    product v i j = product v i k := by
  unfold product avg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j k)) _ _ ?_
  intro π
  change _ = v (π (Equiv.swap j k i)) * v (π (Equiv.swap j k k))
  rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hk)]

theorem rowZero (v : K → ℝ) (h : ∑ i, v i = 0) (i : K) :
    ∑ j, product v i j = 0 := by
  unfold product
  rw [← total (fun j (π : Equiv.Perm K) => v (π i)*v (π j))]
  simp_rw [← mul_sum,Equiv.sum_comp,h,mul_zero]
  simp [avg]

theorem offDiagonal (v : K → ℝ) (h : ∑ i, v i = 0) {i j : K} (ne : j ≠ i) :
    product v i j = -avg (fun k => v k ^ 2) / (Fintype.card K - 1 : ℝ) := by
  have pos : 1 < Fintype.card K := Fintype.one_lt_card_iff.mpr ⟨j,i,ne⟩
  have e := rowZero v h i
  rw [← sum_erase_add _ _ (mem_univ i),diagonal] at e
  have s : (∑ k ∈ univ.erase i, product v i k) =
      ∑ _k ∈ univ.erase i, product v i j :=
    sum_congr rfl fun k hk => exchange v (mem_erase.mp hk).1 ne
  rw [s,sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,
    Nat.cast_sub pos.le,Nat.cast_one] at e
  rw [eq_div_iff (sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast pos)))]
  linarith

end
end CausalEconometrics.Redraw
