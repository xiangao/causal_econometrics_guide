import ProfileInference.BCFBias

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

/-- In the package the two latent forests have scales a and b(D).
Both the control prediction and the contrast contain the moderator. -/
structure Scales where
  offset : ℝ
  s : ℝ
  a : ℝ
  b₀ : ℝ
  b₁ : ℝ
  lU : ℝ
  lV : ℝ
  σ : ℝ
  noisePos : 0 < σ

namespace Scales
variable (P : Scales)

def b (d : ℝ) := P.b₀ + (P.b₁-P.b₀)*d
def mu (g h : ℝ) := P.offset + P.s*(P.a*g + P.b₀*h)
def tau (h : ℝ) := P.s*(P.b₁-P.b₀)*h
def fitted (g h d : ℝ) := P.offset + P.s*(P.a*g + P.b d*h)

theorem reported (g h d : ℝ) : P.fitted g h d = P.mu g h + d*P.tau h := by
  unfold fitted mu b tau
  ring

theorem contrast (g h : ℝ) : P.fitted g h 1 - P.fitted g h 0 = P.tau h := by
  simp [reported]

theorem priorCov {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G H : Ω → ℝ} (hg : MemLp G 2 μ) (hh : MemLp H 2 μ) (hi : IndepFun G H μ) :
    cov[fun x => P.mu (G x) (H x),fun x => P.tau (H x); μ] =
      P.s^2 * P.b₀ * (P.b₁-P.b₀) * Var[H; μ] := by
  let M := P.a • G + P.b₀ • H
  have hu : MemLp (P.a • G) 2 μ := hg.const_mul P.a
  have hv : MemLp (P.b₀ • H) 2 μ := hh.const_mul P.b₀
  have hm : Integrable (P.s • M) μ := ((hu.add hv).const_mul P.s).integrable (by norm_num)
  change cov[fun x => P.offset + (P.s • M) x, (P.s*(P.b₁-P.b₀)) • H; μ] = _
  rw [covariance_const_add_left hm,covariance_smul_right,covariance_smul_left]
  unfold M
  rw [covariance_add_left hu hv hh,covariance_smul_left,covariance_smul_left,
    hi.covariance_eq_zero hg hh,covariance_self hh.aestronglyMeasurable.aemeasurable]
  ring

variable {I A B : Type} (U : Matrix I A ℝ) (V : Matrix I B ℝ) (D : I → ℝ)

def baseDesign := (P.s*P.a*P.lU/P.σ) • U
def modDesign := Matrix.of fun i j => P.s*P.b (D i)*P.lV/P.σ * V i j
def design := fromCols (P.baseDesign U) (P.modDesign V D)

variable [Fintype A] [Fintype B]

theorem designFit (u : A → ℝ) (v : B → ℝ) (i : I) :
    P.offset + P.σ * (P.design U V D *ᵥ Sum.elim u v) i =
      P.fitted (P.lU*(U *ᵥ u) i) (P.lV*(V *ᵥ v) i) (D i) := by
  have e : (P.modDesign V D *ᵥ v) i = P.s*P.b (D i)*P.lV/P.σ * (V *ᵥ v) i := by
    simp only [modDesign,mulVec,dotProduct,of_apply,Finset.mul_sum,mul_assoc]
  rw [design,fromCols_mulVec_sumElim,Pi.add_apply,e,baseDesign,smul_mulVec,Pi.smul_apply,
    smul_eq_mul,fitted]
  have := P.noisePos
  field_simp

variable [Fintype I]
def ate : A ⊕ B → ℝ := Sum.elim 0 (fun j => ∑ i, P.tau (P.lV*V i j) / Fintype.card I)

theorem forestATE (u : A → ℝ) (v : B → ℝ) :
    (P.ate (A := A) V) ⬝ᵥ Sum.elim u v =
      (∑ i, P.tau (P.lV*(V *ᵥ v) i)) / Fintype.card I := by
  simp only [ate,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,zero_add,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mulVec,dotProduct,tau,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [DecidableEq A] [DecidableEq B]

def outcome (y : I → ℝ) := fun i => (y i - P.offset)/P.σ

theorem packageShift (y r : I → ℝ) :
    posteriorMean (P.design U V D) (P.outcome (y+r)) (P.ate V) -
      posteriorMean (P.design U V D) (P.outcome y) (P.ate V) =
      (weights (P.design U V D) (P.ate V) ⬝ᵥ r) / P.σ := by
  have e : P.outcome (y+r) = P.outcome y + (fun i => r i/P.σ) := by
    ext i
    simp only [outcome,Pi.add_apply]
    ring
  rw [e,prognosticShift]
  simp only [dotProduct,Finset.sum_div,mul_div_assoc]

end Scales

end
end CausalEconometrics.BCF
