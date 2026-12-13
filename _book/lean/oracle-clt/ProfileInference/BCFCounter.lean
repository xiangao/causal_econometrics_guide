import ProfileInference.BCFEffect

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

namespace Example

/-- Two six-person strata. The prognostic tree splits at 1/2 on the
exact score. The moderator tree is a stump. -/
abbrev Person := Fin 2 × Fin 6
def score (i : Person) : ℝ := if i.1 = 0 then 1/3 else 2/3
def D (i : Person) : ℝ := if i.2.val < 2 + 2*i.1.val then 1 else 0
def Y (i : Person) : ℝ := if i.1 = 0 then -1 else 1
def U : Matrix Person (Fin 2) ℝ :=
  Matrix.of fun i k => if (if score i < 1/2 then 0 else 1 : Fin 2) = k then 1 else 0
def V : Matrix Person (Fin 1) ℝ := Matrix.of fun _ _ => 1
def P : Scales := ⟨0,1,1,-1,1,1,1,1,by norm_num⟩
def Z := P.design U V D
def truth := Sum.elim (![-1,1] : Fin 2 → ℝ) (0 : Fin 1 → ℝ)
def solution := Sum.elim (![-70/83,70/83] : Fin 2 → ℝ) (![4/83] : Fin 1 → ℝ)

theorem overlap (k : Fin 2) :
    0 < score (k,0) ∧ score (k,0) < 1 ∧
      (∑ j, D (k,j)) / 6 = score (k,0) := by
  fin_cases k <;> simp only [Fin.sum_univ_succ] <;> norm_num [score,D,Fin.sum_univ_succ]

theorem correct : Z *ᵥ truth = Y ∧ P.ate (A := Fin 2) V ⬝ᵥ truth = 0 := by
  constructor
  · ext i
    rcases i with ⟨k,j⟩
    rw [Z,Scales.design,truth,fromCols_mulVec_sumElim,mulVec_zero,add_zero]
    fin_cases k <;> norm_num [Scales.baseDesign,P,U,Y,score,mulVec,dotProduct,Fin.sum_univ_succ]
  simp [Scales.ate,truth,dotProduct,Fintype.sum_sum_type]

set_option maxHeartbeats 800000 in
theorem computed : center Z Y = solution := by
  apply solveNormal
  rw [Z,Scales.design,solution,fromCols_mulVec_sumElim,transpose_fromCols,fromRows_mulVec]
  ext (k|k) <;> fin_cases k <;>
    norm_num [Scales.baseDesign,Scales.modDesign,Scales.b,P,U,V,Y,D,score,
      Function.swap,vecHead,vecTail,mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem exactShift :
    posteriorMean Z Y (P.ate V) - posteriorMean Z 0 (P.ate V) = 8/83 := by
  rw [gaussianMean Z Y,computed,response, dotProduct_zero,sub_zero,solution,Scales.forestATE]
  norm_num [Scales.tau,P,V,mulVec,dotProduct,Person,Fintype.sum_prod_type,Fin.sum_univ_succ]

/-- With direct D coding the two reported surfaces use disjoint
leaf sets. The same prognostic change still affects the contrast. -/
def direct : Scales := { P with b₀ := 0 }
def W := direct.design U V D
def directSol := Sum.elim (![-178/203,166/203] : Fin 2 → ℝ) (![2/29] : Fin 1 → ℝ)

set_option maxHeartbeats 800000 in
theorem directFit : center W Y = directSol := by
  apply solveNormal
  rw [W,Scales.design,directSol,fromCols_mulVec_sumElim,transpose_fromCols,fromRows_mulVec]
  ext (k|k) <;> fin_cases k <;>
    norm_num [Scales.baseDesign,Scales.modDesign,Scales.b,direct,P,U,V,Y,D,score,
      Function.swap,vecHead,vecTail,mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem separateShift :
    posteriorMean W Y (direct.ate V) - posteriorMean W 0 (direct.ate V) = 2/29 := by
  rw [gaussianMean W Y,directFit,response,dotProduct_zero,sub_zero,directSol,Scales.forestATE]
  norm_num [Scales.tau,direct,P,V,mulVec,dotProduct,Person,Fintype.sum_prod_type,Fin.sum_univ_succ]

def residualized := direct.modDesign V (D - score)

theorem centeredBalance : residualizedᵀ * U = 0 := by
  ext j k
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_succ]
  fin_cases j
  fin_cases k <;>
    norm_num [residualized,Scales.modDesign,Scales.b,direct,P,U,V,D,score,
      Function.swap]

theorem centeredShift (y : Person → ℝ) (v : Fin 2 → ℝ) :
    posteriorMean (fromCols U residualized) (y + U *ᵥ v) (Pi.single (.inr 0) 1) =
      posteriorMean (fromCols U residualized) y (Pi.single (.inr 0) 1) :=
  (allContrasts U residualized y).mpr centeredBalance v 0

end Example

end
end CausalEconometrics.BCF
