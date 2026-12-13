import CausalEconometricsLean.GESLimit

namespace CausalEconometrics.Discovery.GES

variable {V : Type*}

open Matrix
open scoped Classical

noncomputable def block (S : Matrix V V ℝ) (P : Finset V) :=
  S.submatrix (fun i : P => i.val) (fun i : P => i.val)

noncomputable def condCov (S : Matrix V V ℝ) (P : Finset V) : Matrix V V ℝ := fun i j =>
  S i j - ∑ k : P, (∑ l : P, S i l * (block S P)⁻¹ l k) * S k j

theorem diagonal (S : Matrix V V ℝ) (P : Finset V) (i : V) :
    condCov S P i i = regressionVariance S P i := rfl

theorem symmetry {S : Matrix V V ℝ} (sym : S.IsSymm) (P : Finset V) (i j : V) :
    condCov S P j i = condCov S P i j := by
  have e : (block S P)ᵀ = block S P := by ext; exact sym.apply _ _
  have t : (block S P)⁻¹ᵀ = (block S P)⁻¹ := by rw [transpose_nonsing_inv,e]
  unfold condCov
  rw [sym.apply i j]
  simp only [Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  have a : (block S P)⁻¹ k l = (block S P)⁻¹ l k := congrFun (congrFun t l) k
  rw [a,sym.apply k j,sym.apply i l]
  ring

/-- Eliminate an arbitrary parent block before adding one or two vertices. -/
theorem splitMinor {I : Type} [Fintype I] [DecidableEq I] {S : Matrix V V ℝ} {P Q : Finset V}
    (pos : 0 < covarianceMinor S P) (v : I → V) (e : (P ⊕ I) ≃ Q)
    (base : ∀ i : P, (e (.inl i)).val = i.val)
    (tail : ∀ j : I, (e (.inr j)).val = v j) :
    covarianceMinor S Q = covarianceMinor S P * ((condCov S P).submatrix v v).det := by
  let A := block S P
  let B : Matrix P I ℝ := fun i j => S i (v j)
  let C : Matrix I P ℝ := fun i j => S (v i) j
  let D := S.submatrix v v
  have blocks : (block S Q).submatrix e e = fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> simp [block,base,tail,A,B,C,D]
  letI : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr pos.ne')
  have factor := det_fromBlocks₁₁ A B C D
  rw [← blocks,det_submatrix_equiv_self,invOf_eq_nonsing_inv] at factor
  exact factor

end CausalEconometrics.Discovery.GES
