import OracleCLT

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (X : Matrix I J ℝ)

/-- Work in units of one prior SD for each latent leaf, and one noise
SD for the response. Columns may be repeated or linearly dependent. -/
def gram := 1 + Xᵀ * X
def solve (v : J → ℝ) := (gram X)⁻¹ *ᵥ v
def center (y : I → ℝ) := solve X (Xᵀ *ᵥ y)
def weights (c : J → ℝ) := X *ᵥ solve X c

omit [Fintype J] in
theorem gramPositive : (gram X).PosDef := by
  apply PosDef.one.add_posSemidef
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X

theorem solveSpec (v : J → ℝ) : gram X *ᵥ solve X v = v := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp
    (gramPositive X).isUnit),one_mulVec]

theorem uniqueSolve (v z : J → ℝ) (h : gram X *ᵥ z = v) : solve X v = z :=
  Matrix.mulVec_injective_of_isUnit (gramPositive X).isUnit ((solveSpec X v).trans h.symm)

theorem normal (y : I → ℝ) :
    Xᵀ *ᵥ (y - X *ᵥ center X y) = center X y := by
  have h : gram X *ᵥ center X y = Xᵀ *ᵥ y := solveSpec _ _
  rw [gram,add_mulVec,one_mulVec,← mulVec_mulVec] at h
  rw [mulVec_sub,← h,add_sub_cancel_right]

omit [DecidableEq J] in
theorem adjointDot (r : I → ℝ) (d : J → ℝ) :
    r ⬝ᵥ (X *ᵥ d) = (Xᵀ *ᵥ r) ⬝ᵥ d := by rw [mulVec_transpose,dotProduct_mulVec]

theorem gramDot (u v : J → ℝ) :
    (gram X *ᵥ u) ⬝ᵥ v = u ⬝ᵥ v + (X *ᵥ u) ⬝ᵥ (X *ᵥ v) := by
  rw [gram,add_mulVec,one_mulVec,← mulVec_mulVec,add_dotProduct,← adjointDot]

theorem dual (c : J → ℝ) (y : I → ℝ) :
    c ⬝ᵥ center X y = weights X c ⬝ᵥ y := by
  calc
    _ = (gram X *ᵥ solve X c) ⬝ᵥ center X y := by rw [solveSpec]
    _ = (gram X *ᵥ center X y) ⬝ᵥ solve X c := by
      rw [gramDot,gramDot,dotProduct_comm (solve X c),dotProduct_comm (X *ᵥ solve X c)]
    _ = _ := by rw [center,solveSpec,← adjointDot,dotProduct_comm,weights]

def loss (y : I → ℝ) (z : J → ℝ) :=
  z ⬝ᵥ z + (y - X *ᵥ z) ⬝ᵥ (y - X *ᵥ z)

theorem shifted (y : I → ℝ) (d : J → ℝ) :
    loss X y (center X y + d) =
      loss X y (center X y) + d ⬝ᵥ d + (X *ᵥ d) ⬝ᵥ (X *ᵥ d) := by
  unfold loss
  rw [mulVec_add,← sub_sub]
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub]
  rw [dotProduct_comm d (center X y),dotProduct_comm (X *ᵥ d) y,
    dotProduct_comm (X *ᵥ d) (X *ᵥ center X y)]
  have h := adjointDot X (y - X *ᵥ center X y) d
  rw [normal,sub_dotProduct] at h
  linarith

theorem reflection (y : I → ℝ) (z : J → ℝ) :
    loss X y (center X y + center X y - z) = loss X y z := by
  let m := center X y
  have e := shifted X y (z-m)
  have h := shifted X y (-(z-m))
  rw [show center X y + (z-m) = z by unfold m; abel] at e
  rw [show center X y + -(z-m) = m+m-z by unfold m; abel,mulVec_neg] at h
  simp only [neg_dotProduct,dotProduct_neg,neg_neg] at h
  exact h.trans e.symm

end
end CausalEconometrics.BCF
