import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace CausalEconometrics.Dose
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {ι : Type} [Fintype ι]

abbrev Vec (I : Type) [Fintype I] := EuclideanSpace ℝ I
abbrev Space (I : Type) [Fintype I] := Submodule ℝ (Vec I)

def normalized (w : ι → ℝ) : Vec ι :=
  WithLp.toLp 2 (fun i => w i / ∑ j, w j)

/-- Divide by the sample mean and average as in dr_estimate. -/
theorem meanCorrection (w : ι → ℝ) (y : Vec ι) [Nonempty ι] :
    (∑ i, w i / ((∑ j, w j) / (Fintype.card ι : ℝ)) * y i) / Fintype.card ι =
    ⟪normalized w,y⟫ := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_div,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [normalized,WithLp.ofLp_toLp,Real.inner_apply]
  rw [div_div_eq_mul_div]
  ring_nf
  field_simp

/-- W is the column space of the outcome design. a represents its
standardized prediction, k the normalized kernel or paired difference. -/
def estimate (W : Space ι) (a k y : Vec ι) : ℝ :=
  ⟪a,W.starProjection y⟫ + ⟪k,y-W.starProjection y⟫

def weight (W : Space ι) (a k : Vec ι) : Vec ι :=
  a + Wᗮ.starProjection k

variable (W : Space ι) (a k : Vec ι)

theorem kernelLinear (ha : a ∈ W) (y : Vec ι) :
    estimate W a k y = ⟪weight W a k,y⟫ := by
  rw [estimate,weight,inner_add_left,Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right W a,
    Submodule.starProjection_eq_self_iff.mpr ha,Submodule.starProjection_orthogonal_val]

theorem kernelPair (a₀ k₀ y : Vec ι) :
    estimate W a k y - estimate W a₀ k₀ y = estimate W (a-a₀) (k-k₀) y := by
  simp only [estimate,inner_sub_left]
  ring

theorem reproduces (m : Vec ι) (hm : m ∈ W) :
    ⟪weight W a k,m⟫ = ⟪a,m⟫ := by
  rw [weight,inner_add_left,(W.mem_orthogonal' _).mp
    (Wᗮ.starProjection_apply_mem k) m hm,add_zero]

theorem kernelError (ha : a ∈ W) (m : Vec ι) (hm : m ∈ W) (σ : ℝ) (z : Vec ι) :
    estimate W a k (m + σ • z) - ⟪a,m⟫ = σ * ⟪weight W a k,z⟫ := by
  rw [kernelLinear W a k ha,inner_add_right,reproduces W a k m hm,real_inner_smul_right]
  ring

theorem kernelNorm (ha : a ∈ W) :
    ‖weight W a k‖^2 = ‖a‖^2 + ‖Wᗮ.starProjection k‖^2 := by
  have h := (W.mem_orthogonal _).mp (Wᗮ.starProjection_apply_mem k) a ha
  rw [weight,norm_add_sq_real,h]
  ring

end
end CausalEconometrics.Dose
