import ProfileInference.KernelFit

open MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace CausalEconometrics.Dose
noncomputable section
open scoped RealInnerProductSpace
open Module
variable {ι : Type} [Fintype ι]

/-- Extra column for the variance fit only. -/
def augment (W : Space ι) (k : Vec ι) : Space ι := W ⊔ ℝ ∙ k

def df (A : Space ι) := finrank ℝ Aᗮ

variable (W : Space ι) (k : Vec ι)

theorem within : W ≤ augment W k := le_sup_left

theorem extra : k ∈ augment W k :=
  (le_sup_right : ℝ ∙ k ≤ augment W k) (Submodule.mem_span_singleton_self k)

theorem residualInside : Wᗮ.starProjection k ∈ augment W k := by
  rw [Submodule.starProjection_orthogonal_val]
  exact (augment W k).sub_mem (extra W k) (within W k (W.starProjection_apply_mem k))

theorem weightInside {a : Vec ι} (ha : a ∈ W) :
    weight W a k ∈ augment W k :=
  (augment W k).add_mem (within W k ha) (residualInside W k)

theorem residualZero : Wᗮ.starProjection k = 0 ↔ k ∈ W := by
  rw [Submodule.starProjection_orthogonal_val,sub_eq_zero,eq_comm,
    Submodule.starProjection_eq_self_iff]

theorem noExtra (hk : k ∈ W) : augment W k = W :=
  sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem k W).mpr hk)

theorem dfCount : df W = Fintype.card ι - finrank ℝ W := by
  have h := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace] at h
  unfold df
  omega

theorem kernelDF (hk : k ∉ W) : df (augment W k) = Fintype.card ι - finrank ℝ W - 1 := by
  have hd : Disjoint W (ℝ ∙ k) := Submodule.disjoint_span_singleton.mpr (fun h => (hk h).elim)
  have hn : k ≠ 0 := by rintro rfl; exact hk W.zero_mem
  have h := W.finrank_sup_add_finrank_inf_eq (ℝ ∙ k)
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hn] at h
  rw [dfCount,augment,h,Nat.sub_sub]

theorem noiseOnly {m : Vec ι} (hm : m ∈ W) (σ : ℝ) (z : Vec ι) :
    Wᗮ.starProjection (m + σ • z) = σ • Wᗮ.starProjection z := by
  rw [map_add,map_smul,(residualZero W m).mpr hm,zero_add]

/-- The ordinary residual sum of squares still contains the kernel correction. -/
theorem residualSplit (y : Vec ι) (hk : k ∉ W) :
    ‖Wᗮ.starProjection y‖^2 = ‖(augment W k)ᗮ.starProjection y‖^2 +
      ⟪k,Wᗮ.starProjection y⟫^2 / ‖Wᗮ.starProjection k‖^2 := by
  let u := Wᗮ.starProjection k
  let c := ⟪u,y⟫ / ‖u‖^2
  have hu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr (mt (residualZero W k).mp hk)
  have he : (augment W k).starProjection y = W.starProjection y + c • u := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (augment W k).add_mem (within W k (W.starProjection_apply_mem y))
        ((augment W k).smul_mem c (residualInside W k))
    have H : y - (W.starProjection y + c • u) ∈ (augment W k)ᗮ := by
      rw [augment,← Submodule.inf_orthogonal,Submodule.mem_inf,← sub_sub]
      have h₁ := Wᗮ.sub_mem (W.sub_starProjection_mem_orthogonal y)
        (Wᗮ.smul_mem c (Wᗮ.starProjection_apply_mem k))
      refine ⟨h₁,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
      have e := (W.mem_orthogonal _).mp h₁ (W.starProjection k) (W.starProjection_apply_mem k)
      rw [show k = u + W.starProjection k by simp [u,Submodule.starProjection_orthogonal_val],
        inner_add_left,e,add_zero,inner_sub_right,inner_sub_right,
        (W.mem_orthogonal' _).mp (Wᗮ.starProjection_apply_mem k) _ (W.starProjection_apply_mem y),
        sub_zero,real_inner_smul_right,real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero 2 hu)).symm
    exact ((augment W k).mem_orthogonal' _).mp H
  have hr : Wᗮ.starProjection y = (augment W k)ᗮ.starProjection y + c • u := by
    rw [Submodule.starProjection_orthogonal_val,Submodule.starProjection_orthogonal_val,he]
    abel
  rw [← Wᗮ.inner_starProjection_left_eq_right k y,hr,norm_add_sq_real,
    ((augment W k).mem_orthogonal' _).mp ((augment W k)ᗮ.starProjection_apply_mem y)
      _ ((augment W k).smul_mem c (residualInside W k)),norm_smul,mul_pow,Real.norm_eq_abs,
    sq_abs, mul_zero,add_zero]
  change _ + (⟪u,y⟫ / ‖u‖^2)^2 * ‖u‖^2 = _ + ⟪u,y⟫^2 / ‖u‖^2
  field_simp

end
end CausalEconometrics.Dose
