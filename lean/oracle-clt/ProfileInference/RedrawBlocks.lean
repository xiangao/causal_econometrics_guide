import ProfileInference.FormulaCells

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.Redraw
noncomputable section

open Formula
variable {K B : Type} [DecidableEq K] [DecidableEq B]

def blocks (b : K → B) : Subgroup (Equiv.Perm K) where
  carrier := {e | ∀ i, b (e i) = b i}
  one_mem' _ := rfl
  mul_mem' {x y} hx hy i := (hx (y i)).trans (hy i)
  inv_mem' {x} hx i := by simpa using (hx (x⁻¹ i)).symm

omit [DecidableEq B] in
theorem inside (b : K → B) {i j : K} (h : b i = b j) :
    Equiv.swap i j ∈ blocks b := by
  intro k
  by_cases a : k = i
  · simpa [a] using h.symm
  by_cases c : k = j
  · simpa [c] using h
  rw [Equiv.swap_apply_of_ne_of_ne a c]

variable [Fintype K] (b : K → B) (g : K → ℝ)
def cell (b : K → B) (i : K) := univ.filter (fun j => b j = b i)
def meanAt (i : K) := (∑ j ∈ cell b i, g j) / (cell b i).card

omit [DecidableEq K] in
theorem preserve (e : blocks b) (i : K) :
    ∑ j ∈ cell b i, g (e.val j) = ∑ j ∈ cell b i, g j := by
  simp only [cell,sum_filter]
  simpa only [show ∀ j, b (e.val j) = b j from e.property] using
    (Equiv.sum_comp e.val (fun j => if b j = b i then g j else 0))

variable [Fintype (blocks b)]

omit [Fintype K] [DecidableEq B] in
theorem common {i j : K} (h : b i = b j) :
    avg (fun e : blocks b => g (e.val i)) = avg (fun e : blocks b => g (e.val j)) := by
  let τ : blocks b := ⟨_,inside b h⟩
  unfold avg
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ ?_
  intro e
  change g (e.val i) = g (e.val (Equiv.swap i j j))
  rw [Equiv.swap_apply_right]

theorem designMean (i : K) :
    avg (fun e : blocks b => g (e.val i)) = meanAt b g i := by
  have hp : 0 < (cell b i).card := card_pos.mpr ⟨i,by simp [cell]⟩
  rw [meanAt,eq_div_iff (by positivity),mul_comm,← nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ j ∈ cell b i, avg (fun e : blocks b => g (e.val j)) :=
      sum_congr rfl fun j hj => common b g (mem_filter.mp hj).2.symm
    _ = _ := by
      unfold avg
      rw [← sum_div,sum_comm]
      simp_rw [preserve]
      simp [mul_div_cancel_left₀, Fintype.card_ne_zero]

theorem expected (w : K → ℝ) :
    avg (fun e : blocks b => ∑ i, w i * g (e.val i)) = ∑ i, w i * meanAt b g i := by
  rw [total (fun i (e : blocks b) => w i * g (e.val i))]
  refine sum_congr rfl fun i _ => ?_
  rw [← designMean,avg,avg,← mul_sum,mul_div_assoc]

end
end CausalEconometrics.Redraw
