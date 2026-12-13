import ProfileInference.CutoffFit

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

open scoped RealInnerProductSpace Matrix
open CausalEconometrics.Dose
variable {ι : Type} [Fintype ι]

variable {x k : ι → ℝ}

theorem linearRank {i j : ι} (hi : 0 < k i) (hj : 0 < k j) (ne : x i ≠ x j) :
    Rank 2 x k := by
  rw [rankIff,Fintype.linearIndependent_iff]
  intro b e l
  have h (s : ι) (hs : 0 < k s) : b 0 + b 1 * x s = 0 := by
    have t := congrArg (fun z : Vec ι => z s) e
    simp [Fin.sum_univ_succ,design,scaleRows] at t
    apply (mul_eq_zero.mp (show Real.sqrt (k s) * (b 0 + b 1 * x s) = 0 by
      linear_combination t)).resolve_left (Real.sqrt_pos.mpr hs).ne'
  have d : b 1 = 0 := (mul_eq_zero.mp (show (x i - x j) * b 1 = 0 by
    linear_combination h i hi - h j hj)).resolve_left (sub_ne_zero.mpr ne)
  fin_cases l
  · simpa [d] using h i hi
  · exact d

theorem quadraticRank {i j t : ι} (hi : 0 < k i) (hj : 0 < k j) (ht : 0 < k t)
    (ij : x i ≠ x j) (it : x i ≠ x t) (jt : x j ≠ x t) : Rank 3 x k := by
  rw [rankIff,Fintype.linearIndependent_iff]
  intro b e l
  have h (s : ι) (hs : 0 < k s) : b 0 + b 1 * x s + b 2 * x s ^ 2 = 0 := by
    have z := congrArg (fun v : Vec ι => v s) e
    simp [Fin.sum_univ_succ,design,scaleRows] at z
    exact (mul_eq_zero.mp (show Real.sqrt (k s) * (b 0 + b 1*x s + b 2*x s^2) = 0 by
      linear_combination z)).resolve_left (Real.sqrt_pos.mpr hs).ne'
  have d (s : ι) (hs : 0 < k s) (ne : x i ≠ x s) :
      b 1 + b 2*(x i + x s) = 0 := (mul_eq_zero.mp
    (show (x i - x s) * (b 1 + b 2*(x i + x s)) = 0 by
      linear_combination h i hi - h s hs)).resolve_left (sub_ne_zero.mpr ne)
  have b2 : b 2 = 0 := (mul_eq_zero.mp (show (x j - x t)*b 2 = 0 by
    linear_combination d j hj ij - d t ht it)).resolve_left (sub_ne_zero.mpr jt)
  have b1 : b 1 = 0 := by simpa [b2] using d j hj ij
  fin_cases l
  · simpa [b1,b2] using h i hi
  · exact b1
  · exact b2

theorem inside {h t : ℝ} (hh : 0 < h) :
    0 < triangle h t ↔ |t| < h := by
  rw [triangle,lt_max_iff,lt_self_iff_false,false_or,sub_pos,div_lt_one hh]

end
end CausalEconometrics.Cutoff
