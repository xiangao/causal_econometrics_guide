import ProfileInference.KernelDesign

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

open scoped RealInnerProductSpace Matrix
open CausalEconometrics.Dose
variable {ι : Type} [Fintype ι]

/-- A kernel is evaluated on centered scores. A zero weight drops a row. -/
def triangle (h t : ℝ) := max 0 (1 - |t|/h)
def scaleRows (k y : ι → ℝ) : Vec ι := WithLp.toLp 2 (fun i => Real.sqrt (k i) * y i)
def design (n : ℕ) (x k : ι → ℝ) (j : Fin n) : Vec ι :=
  scaleRows k (fun i => x i ^ j.val)
def Rank (n : ℕ) (x k : ι → ℝ) := IsUnit (gram (design n x k)).det
def fit (n : ℕ) (x k y : ι → ℝ) := ols (design n x k) (scaleRows k y)
def target {n : ℕ} (j : Fin n) (i : Fin n) : ℝ := if i = j then 1 else 0
def row {n : ℕ} (j : Fin n) (x k : ι → ℝ) (i : ι) :=
  prediction (design n x k) (target j) i * Real.sqrt (k i)
def eval (a y : ι → ℝ) := ∑ i, a i * y i

variable {n : ℕ} {x k : ι → ℝ}

theorem rankIff : Rank n x k ↔ LinearIndependent ℝ (design n x k) := by
  rw [Rank,isUnit_iff_ne_zero,← Matrix.det_gram_ne_zero_iff_linearIndependent]
  rfl

theorem minimizes (h : Rank n x k) (y : ι → ℝ) (b : Fin n → ℝ) :
    ‖scaleRows k y - fitted (design n x k) (fit n x k y)‖ ≤
      ‖scaleRows k y - fitted (design n x k) b‖ := by
  rw [fit,← olsProjection _ h,Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow _ from ⟨0,by rintro _ ⟨a,rfl⟩; exact norm_nonneg _⟩)
    (⟨_,fittedMem (design n x k) b⟩ : columns (design n x k))

theorem rowDot (j : Fin n) (y : ι → ℝ) :
    eval (row j x k) y = ⟪prediction (design n x k) (target j),scaleRows k y⟫ := by
  simp [eval,row,PiLp.inner_apply,scaleRows,mul_assoc,mul_comm]

theorem coefficient (h : Rank n x k) (j : Fin n) (y : ι → ℝ) :
    eval (row j x k) y = fit n x k y j := by
  let X := design n x k
  have m : prediction X (target j) ∈ columns X := fittedMem X _
  rw [rowDot,← Submodule.starProjection_eq_self_iff.mpr m,
    Submodule.inner_starProjection_left_eq_right,olsProjection X h,standardized X h]
  simp [target,fit,X]

theorem reproduce (h : Rank n x k) (j r : Fin n) :
    eval (row j x k) (fun i => x i ^ r.val) = if r = j then 1 else 0 := by
  rw [rowDot,real_inner_comm]
  exact predictionBalances _ h (target j) r

theorem loss (hk : ∀ i, 0 ≤ k i) (y f : ι → ℝ) :
    ‖scaleRows k y - scaleRows k f‖^2 = ∑ i, k i * (y i - f i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro i _
  simp only [PiLp.sub_apply,scaleRows,← mul_sub,mul_pow,
    Real.sq_sqrt (hk i)]

end
end CausalEconometrics.Cutoff
