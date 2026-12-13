import ProfileInference.BLPGram

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  [Fintype I] [DecidableEq I] {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}
namespace Model
variable (M : Model μ I)

theorem columnLp (k : I) : MemLp (M.x k) 2 μ :=
  MemLp.of_bound (M.mx k).aestronglyMeasurable 1
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact M.unit k z)

theorem predLp (b : I → ℝ) : MemLp (predict M.x b) 2 μ :=
  memLp_finsetSum _ (fun k _ => (M.columnLp k).mul_const (b k))

theorem scoreLp : MemLp M.score 2 μ := by
  have h : MemLp (M.score - predict M.x M.b) 2 μ := M.moment
  simpa using h.add (M.predLp M.b)

def loss (τ : Z → ℝ) (b : I → ℝ) := ∫ z, (τ z - predict M.x b z)^2 ∂μ

theorem gramApply (b : I → ℝ) (j : I) :
    (gram μ M.x *ᵥ b) j = ∫ z, M.x j z * predict M.x b z ∂μ := by
  simp only [gram,Matrix.mulVec,dotProduct,Matrix.of_apply,predict,Finset.mul_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (M.productInt j k).mul_const (b k))]
  simp only [integral_mul_const]

theorem strict (b : I → ℝ) (ne : b ≠ 0) : 0 < ∫ z, (predict M.x b z)^2 ∂μ := by
  have nn (z) := sq_nonneg (predict M.x b z)
  refine (integral_nonneg nn).lt_of_ne ?_
  intro e
  have ae := (integral_eq_zero_iff_of_nonneg nn (M.predLp b).integrable_sq).mp e.symm
  apply ne
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr M.rank))
  rw [Matrix.mulVec_zero]
  funext j
  rw [M.gramApply]
  apply integral_eq_zero_of_ae
  filter_upwards [ae] with z hz
  change (predict M.x b z)^2 = 0 at hz
  simp [sq_eq_zero_iff.mp hz]

variable {τ : Z → ℝ}
theorem residualOrthogonal (lp : MemLp τ 2 μ)
    (bridge : ∀ j, ∫ z, M.x j z * (τ z - M.score z) ∂μ = 0) (d : I → ℝ) :
    ∫ z, predict M.x d z * (τ z - predict M.x M.b z) ∂μ = 0 := by
  let r := τ - predict M.x M.b
  have ir (j) : Integrable (fun z => M.x j z * r z) μ := (M.columnLp j).integrable_mul (lp.sub (M.predLp M.b))
  have zero (j) : ∫ z, M.x j z * r z ∂μ = 0 := by
    have e (z) : M.x j z * r z =
        M.x j z * (τ z - M.score z) + M.component j z := by
      simp only [r,Pi.sub_apply,component,residual]; ring
    simp only [e]
    rw [integral_add (f := fun z => M.x j z * (τ z - M.score z)) ((M.columnLp j).integrable_mul (lp.sub M.scoreLp))
      ((M.componentLp j).integrable (by norm_num)),bridge,
      show ∫ z, M.component j z ∂μ = 0 from M.normal j,add_zero]
  have e (z) : predict M.x d z * (τ z - predict M.x M.b z) =
      ∑ j, (M.x j z * r z) * d j := by
    simp only [predict,Finset.sum_mul,r,Pi.sub_apply,mul_right_comm]
  simp only [e]
  rw [integral_finsetSum _ (fun j _ => (ir j).mul_const (d j))]
  simp only [integral_mul_const,zero,zero_mul,Finset.sum_const_zero]

theorem excess (lp : MemLp τ 2 μ)
    (bridge : ∀ j, ∫ z, M.x j z * (τ z - M.score z) ∂μ = 0) (b : I → ℝ) :
    M.loss τ b = M.loss τ M.b + ∫ z, (predict M.x (b-M.b) z)^2 ∂μ := by
  let d := predict M.x (b-M.b)
  let r := τ - predict M.x M.b
  have l : MemLp r 2 μ := lp.sub (M.predLp M.b)
  have ld : MemLp d 2 μ := M.predLp _
  have e (z) : (τ z - predict M.x b z)^2 = (r z^2+d z^2)-2*(d z*r z) := by
    simp only [d,r,Pi.sub_apply,predict,mul_sub,Finset.sum_sub_distrib]
    ring
  unfold loss
  simp only [e]
  rw [integral_sub (f := fun z => r z^2+d z^2) (g := fun z => 2*(d z*r z)) (l.integrable_sq.add ld.integrable_sq)
      ((ld.integrable_mul l).const_mul 2),integral_add l.integrable_sq ld.integrable_sq,
    integral_const_mul,show ∫ z, d z*r z ∂μ = 0 from M.residualOrthogonal lp bridge _,
    mul_zero,sub_zero]
  rfl

theorem uniqueProjection (lp : MemLp τ 2 μ)
    (bridge : ∀ j, ∫ z, M.x j z * (τ z - M.score z) ∂μ = 0)
    (b : I → ℝ) (ne : b ≠ M.b) : M.loss τ M.b < M.loss τ b := by
  rw [M.excess lp bridge b]
  exact lt_add_of_pos_right _ (M.strict _ (sub_ne_zero.mpr ne))

end Model

end
end CausalEconometrics.BLP
