import ProfileInference.KMProduct

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Influence

structure Rows where
  y : ℕ → ℝ
  event : ℕ → Bool
  w : ℕ → ℝ

namespace Rows
variable (x : Rows) (n : ℕ)

def grid (t : ℝ) := ((range n).image x.y).filter (· ≤ t)
def loss (i : ℕ) := if x.event i then x.w i else 0
def d (t : ℝ) := (∑ i ∈ range n with x.y i = t, x.loss i)/(n:ℝ)
def r (t : ℝ) := scoreMean n (fun i => if t ≤ x.y i then x.w i else 0)
def km (t : ℝ) := survival (x.grid n t) (x.d n) (x.r n)
def mark (G : ℝ → ℝ) (i : ℕ) := x.loss i/G (x.y i)

theorem valid (nonneg : ∀ i < n, 0 ≤ x.w i) (t : ℝ) :
    0 ≤ x.d n t ∧ x.d n t ≤ x.r n t := by
  unfold d r scoreMean
  rw [sum_filter]
  have b (i) (hi : i ∈ range n) : 0 ≤ x.w i := nonneg i (mem_range.mp hi)
  constructor
  · apply div_nonneg _ (Nat.cast_nonneg _)
    apply sum_nonneg
    intro i hi
    unfold loss
    split_ifs <;> first | exact b i hi | exact le_rfl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i hi
  unfold loss
  split_ifs <;> first | exact b i hi | exact le_rfl | linarith

theorem group (G : ℝ → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    remaining (((range n).image x.y).filter p) (x.d n) G =
      1 - scoreMean n (fun i => if p (x.y i) then x.mark G i else 0) := by
  unfold remaining scoreMean mark d
  congr 1
  rw [sum_filter,← sum_fiberwise_of_maps_to (g := x.y) (t := (range n).image x.y)
    (fun _ h => mem_image_of_mem _ h),sum_div]
  apply sum_congr rfl
  intro t _
  rw [div_right_comm, sum_div]
  by_cases h : p t
  · rw [ite_eq_left h]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2,ite_eq_left h]
  rw [ite_eq_right h]
  symm
  exact div_eq_zero_iff.mpr (Or.inl (sum_eq_zero (fun i hi => by
    rw [(mem_filter.mp hi).2,ite_eq_right h])))

theorem earlier {u t : ℝ} (hu : u ≤ t) :
    (x.grid n t).filter (· < u) = ((range n).image x.y).filter (· < u) := by
  ext v
  simp only [grid,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  exact fun h => ⟨⟨h.1,h.2.le.trans hu⟩,h.2⟩

end Rows

end
end CausalEconometrics.KM
