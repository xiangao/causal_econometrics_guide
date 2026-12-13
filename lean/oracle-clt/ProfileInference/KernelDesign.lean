import ProfileInference.KernelFit

open MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace CausalEconometrics.Dose
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {ι : Type} [Fintype ι]

variable {J : Type} [Fintype J] (X : J → Vec ι)

def columns : Space ι := Submodule.span ℝ (Set.range X)

def fitted (b : J → ℝ) : Vec ι := ∑ j, b j • X j

def gram : Matrix J J ℝ := Matrix.of fun i j => ⟪X i,X j⟫

omit [Fintype J] in
theorem columnMem (i : J) : X i ∈ columns X :=
  Submodule.subset_span (Set.mem_range_self i)

theorem fittedMem (b : J → ℝ) : fitted X b ∈ columns X :=
  Submodule.sum_mem _ (fun j _ => (columns X).smul_mem _ (columnMem X j))

theorem cross (b : J → ℝ) (i : J) : ⟪X i,fitted X b⟫ = (gram X *ᵥ b) i := by
  simp [fitted,inner_sum,real_inner_smul_right,Matrix.mulVec,dotProduct,gram,mul_comm]

variable [DecidableEq J]

def solve (v : J → ℝ) := (gram X)⁻¹ *ᵥ v

def prediction (t : J → ℝ) := fitted X (solve X t)

def ols (y : Vec ι) := solve X (fun i => ⟪X i,y⟫)

theorem fullRank (hg : IsUnit (gram X).det) :
    finrank ℝ (columns X) = Fintype.card J := by
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  have h : gram X *ᵥ b = 0 := by
    funext j
    rw [← cross]
    change fitted X b = 0 at hb
    simp [hb]
  have e := congrArg (fun x => (gram X)⁻¹ *ᵥ x) h
  simp [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hg] at e
  simp [e]

theorem predictionBalances (hg : IsUnit (gram X).det) (t : J → ℝ) (j : J) :
    ⟪X j,prediction X t⟫ = t j := by
  rw [prediction,cross,solve,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hg,
    Matrix.one_mulVec]

theorem standardized (hg : IsUnit (gram X).det) (t b : J → ℝ) :
    ⟪prediction X t,fitted X b⟫ = ∑ j, b j * t j := by
  rw [real_inner_comm,fitted, sum_inner]
  simp_rw [real_inner_smul_left,predictionBalances X hg]

theorem olsProjection (hg : IsUnit (gram X).det) (y : Vec ι) :
    (columns X).starProjection y = fitted X (ols X y) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (fittedMem X _)
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    rw [real_inner_comm,inner_sub_right]
    exact sub_eq_zero.mpr (predictionBalances X hg (fun i => ⟪X i,y⟫) j).symm
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_right,hx,mul_zero]

/-- Prediction at the standardized features plus the mean-normalized
kernel correction calculated from the original OLS residuals. -/
def dr (t : J → ℝ) (w : ι → ℝ) (y : Vec ι) :=
  (∑ j, ols X y j * t j) +
    (∑ i, w i / ((∑ j, w j) / (Fintype.card ι : ℝ)) *
      (y-fitted X (ols X y)) i) / Fintype.card ι

theorem drEstimate [Nonempty ι] (hg : IsUnit (gram X).det)
    (t : J → ℝ) (w : ι → ℝ) (y : Vec ι) :
    dr X t w y = estimate (columns X) (prediction X t) (normalized w) y := by
  rw [dr,estimate,olsProjection X hg,standardized X hg,meanCorrection]

end
end CausalEconometrics.Dose
