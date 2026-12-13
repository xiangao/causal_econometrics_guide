import ProfileInference.StaggeredRank

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Staggered
noncomputable section

variable {A N : Type} [AddCommGroup A] [Module ℝ A] [Fintype N]

def loss (X : A →ₗ[ℝ] (N → ℝ)) (y : N → ℝ) (p : A) :=
  ∑ i, (y i - X p i)^2

theorem lossNorm (X : A →ₗ[ℝ] (N → ℝ)) (y : N → ℝ) (p : A) :
    loss X y p = ‖WithLp.toLp 2 y - WithLp.toLp 2 (X p)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [loss, Real.norm_eq_abs]

/-- The parameterization may have a kernel. Select one linear solution
and characterize every minimizer by its fitted panel. -/
theorem leastSquares (X : A →ₗ[ℝ] (N → ℝ)) :
    ∃ L : (N → ℝ) →ₗ[ℝ] A, ∀ y p,
      loss X y p = (∑ i, (X (L y) i - X p i)^2) + loss X y (L y) := by
  let e := (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm
  let F : A →ₗ[ℝ] EuclideanSpace ℝ N := e.toLinearMap.comp X
  let S := F.range
  obtain ⟨R,hr⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let L := R.comp (S.orthogonalProjectionOnto.toLinearMap.comp e.toLinearMap)
  refine ⟨L, fun y p => ?_⟩
  have h : S.starProjection (e y) = F (L y) := by
    rw [Submodule.starProjection_apply]
    exact congrArg Subtype.val (LinearMap.congr_fun hr (S.orthogonalProjectionOnto (e y))).symm
  have fix : S.starProjection (F p) = F p :=
    Submodule.starProjection_eq_self_iff.mpr ⟨p,rfl⟩
  have py := Submodule.norm_sq_eq_add_norm_sq_starProjection (e y - F p) S
  rw [Submodule.starProjection_orthogonal_val, map_sub, fix, h,
    show e y - F p - (F (L y) - F p) = e y - F (L y) by abel] at py
  change loss X y p = loss X (X (L y)) p + loss X y (L y)
  rw [lossNorm, lossNorm, lossNorm]
  exact py

def ols (X : A →ₗ[ℝ] (N → ℝ)) := (leastSquares X).choose

def Best (X : A →ₗ[ℝ] (N → ℝ)) (y : N → ℝ) (p : A) : Prop :=
  ∀ q, loss X y p ≤ loss X y q

theorem olsBest (X : A →ₗ[ℝ] (N → ℝ)) (y : N → ℝ) : Best X y (ols X y) := by
  intro q
  rw [(leastSquares X).choose_spec y q]
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

theorem fitted {X : A →ₗ[ℝ] (N → ℝ)} {y : N → ℝ} {p : A} (h : Best X y p) :
    X (ols X y) = X p := by
  have b := h (ols X y)
  rw [(leastSquares X).choose_spec y p] at b
  have z : (∑ i, (X (ols X y) i - X p i)^2) ≤ 0 := (add_le_iff_nonpos_left).mp b
  have ez := z.antisymm (sum_nonneg fun _ _ => sq_nonneg _)
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp ez i (mem_univ i)))

theorem reproduce (X : A →ₗ[ℝ] (N → ℝ)) (p : A) : X (ols X (X p)) = X p := by
  apply fitted (y := X p)
  intro q
  simpa [loss] using (show 0 ≤ loss X (X p) q from sum_nonneg fun _ _ => sq_nonneg _)

namespace Design
variable {I T G J : Type} [Fintype I] [Fintype T] [Fintype J]
  (D : Design I T G J) {trend : Bool}

theorem slopeUnique (a : D.Anchors trend) (r : D.CellRank) (y : I × T → ℝ)
    (p : D.Params) (hp : Best (D.matrix trend) y p) :
    (ols (D.matrix trend) y).2.2.2 = p.2.2.2 :=
  (D.rankCriterion a).mpr r _ _ (fitted hp)

theorem recovers (a : D.Anchors trend) (r : D.CellRank) (p : D.Params) :
    (ols (D.matrix trend) (D.matrix trend p)).2.2.2 = p.2.2.2 :=
  (D.rankCriterion a).mpr r _ _ (reproduce _ _)

end Design

end
end CausalEconometrics.Staggered
