import ProfileInference.Rates

open Filter
open scoped Topology

namespace CausalEconometrics.ProfileInference
noncomputable section

variable {I J : Type*} [Fintype I]

/-- Map one residual per profile to one estimating equation per feature. -/
def designScore (x : I → J → ℝ) : (I → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun v j := ∑ u, x u j * v u
  map_add' v v' := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r v := by ext; simp [Finset.mul_sum,mul_left_comm]

/-- Small feature scores have a small representative in profile coordinates.
We invert the design transpose only on its range, allowing dependent columns. -/
theorem scoreCorrection (x : I → J → ℝ) (v : ℕ → I → ℝ) (s : ℕ → ℝ)
    (small : ∀ j, Tendsto (fun n => s n * ∑ u, x u j * v n u) atTop (𝓝 0)) :
    ∃ r : ℕ → I → ℝ, (∀ u, Tendsto (fun n => s n * r n u) atTop (𝓝 0)) ∧
      ∀ n j, ∑ u, x u j * (v n u - r n u) = 0 := by
  let A := designScore x
  have surj : A.rangeRestrict.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨y,b,hy⟩
    exact ⟨b,Subtype.ext hy⟩
  obtain ⟨B,right⟩ := LinearMap.exists_rightInverse_of_surjective _ surj
  refine ⟨fun n => B (A.rangeRestrict (v n)),?_,?_⟩
  · have lim : Tendsto (fun n => s n • A.rangeRestrict (v n)) atTop (𝓝 0) :=
      tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr small)
    have mapped := (B.continuous_of_finiteDimensional.tendsto 0).comp lim
    simp only [Function.comp_def,map_zero,map_smul] at mapped
    exact tendsto_pi_nhds.mp mapped
  · intro n j
    have eq : A.rangeRestrict (B (A.rangeRestrict (v n))) = A.rangeRestrict (v n) :=
      DFunLike.congr_fun right (A.rangeRestrict (v n))
    have val : A (B (A.rangeRestrict (v n))) j = A (v n) j :=
      congrFun (congrArg Subtype.val eq) j
    simp only [mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr val.symm

end
end CausalEconometrics.ProfileInference
