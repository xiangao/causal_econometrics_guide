import ProfileInference.BCFMean
import ProfileInference.BCFDesign

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] (U : Matrix I A ℝ) (V : Matrix I B ℝ)

theorem solveNormal (y : I → ℝ) (z : A → ℝ) (h : Uᵀ *ᵥ (y - U *ᵥ z) = z) :
    center U y = z := by
  apply uniqueSolve
  rw [gram,add_mulVec,one_mulVec,← mulVec_mulVec]
  rw [mulVec_sub] at h
  exact (sub_eq_iff_eq_add.mp h).symm

/-- The residual after fitting only prognostic columns determines
whether any of the moderator posterior means move. -/
theorem moderatorZero (y : I → ℝ) :
    center (fromCols U V) y ∘ Sum.inr = 0 ↔
      Vᵀ *ᵥ (y - U *ᵥ center U y) = 0 := by
  constructor
  · intro h
    have e := normal (fromCols U V) y
    rw [fromCols_mulVec,h,mulVec_zero,add_zero,transpose_fromCols,fromRows_mulVec] at e
    have el := congrArg (fun z : A ⊕ B → ℝ => z ∘ Sum.inl) e
    have er := congrArg (fun z : A ⊕ B → ℝ => z ∘ Sum.inr) e
    rw [solveNormal U y (center (fromCols U V) y ∘ Sum.inl) el]
    exact er.trans h
  intro h
  have e : center (fromCols U V) y = Sum.elim (center U y) 0 := by
    apply solveNormal
    rw [fromCols_mulVec_sumElim,mulVec_zero,add_zero,transpose_fromCols,fromRows_mulVec,
      normal,h]
  rw [e]
  rfl

theorem prognosticResidual (v : A → ℝ) :
    U *ᵥ v - U *ᵥ center U (U *ᵥ v) = U *ᵥ solve U v := by
  have e := solveSpec U v
  rw [gram,add_mulVec,one_mulVec,← mulVec_mulVec] at e
  have h : center U (U *ᵥ v) = v - solve U v := by
    apply solveNormal
    rw [mulVec_sub U,sub_sub_cancel]
    exact eq_sub_of_add_eq' e
  rw [h,mulVec_sub,sub_sub_cancel]

/-- Protection for every prognostic signal and every moderator leaf
is equivalent to orthogonality of the two whole design blocks. -/
theorem allSignals :
    (∀ v, center (fromCols U V) (U *ᵥ v) ∘ Sum.inr = 0) ↔ Vᵀ * U = 0 := by
  simp_rw [moderatorZero,prognosticResidual,mulVec_mulVec]
  constructor
  · intro h
    ext j k
    have e := h (gram U *ᵥ Pi.single k 1)
    rw [uniqueSolve U _ (Pi.single k 1) rfl] at e
    simpa [mulVec,dotProduct,Pi.single_apply] using congrFun e j
  intro h v
  rw [h,zero_mulVec]

theorem conditionalChange (y h : I → ℝ) (j : B) :
    posteriorMean (fromCols U V) (y+h) (Pi.single (.inr j) 1) -
      posteriorMean (fromCols U V) y (Pi.single (.inr j) 1) =
      center (fromCols U V) h (.inr j) := by
  rw [prognosticShift,← dual]
  simp

theorem allContrasts (y : I → ℝ) :
    (∀ v j, posteriorMean (fromCols U V) (y + U *ᵥ v) (Pi.single (.inr j) 1) =
      posteriorMean (fromCols U V) y (Pi.single (.inr j) 1)) ↔ Vᵀ * U = 0 := by
  rw [← allSignals]
  apply forall_congr'; intro v
  rw [funext_iff]
  apply forall_congr'; intro j
  rw [← sub_eq_zero,conditionalChange]
  rfl

theorem centeredProtection (D e y : I → ℝ) :
    (∀ v j, posteriorMean (fromCols U (centered V D e)) (y + U *ᵥ v) (Pi.single (.inr j) 1) =
      posteriorMean (fromCols U (centered V D e)) y (Pi.single (.inr j) 1)) ↔
      ∀ j k, ∑ i, (D i - e i) * V i j * U i k = 0 := by
  rw [allContrasts,intersections]

end
end CausalEconometrics.BCF
