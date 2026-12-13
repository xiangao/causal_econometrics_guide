import OracleCLT

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

open MeasureTheory
variable {Λ : Type} [MeasurableSpace Λ]

/-- Fix an observed history. The structural factors depend on the latent
coefficient, while the covariate factors depend only on observable history. -/
def integrated (μ : Measure Λ) (T : ℕ) (f : Λ → ℕ → ℝ) (q : ℕ → ℝ)
    (z : Λ → ℝ) :=
  ∫ l, z l * ∏ t ∈ range T, (f l t * q t) ∂μ

def structural (μ : Measure Λ) (T : ℕ) (f : Λ → ℕ → ℝ) (z : Λ → ℝ) :=
  ∫ l, z l * ∏ t ∈ range T, f l t ∂μ

theorem factorization (μ : Measure Λ) (T : ℕ) (f : Λ → ℕ → ℝ) (q : ℕ → ℝ)
    (z : Λ → ℝ) :
    integrated μ T f q z = structural μ T f z * ∏ t ∈ range T, q t := by
  simp only [integrated,structural,prod_mul_distrib,← mul_assoc,integral_mul_const]

theorem posterior (μ : Measure Λ) (T : ℕ) (f : Λ → ℕ → ℝ) (q : ℕ → ℝ)
    (z : Λ → ℝ) (hq : ∀ t ∈ range T, 0 < q t)
    (hf : 0 < structural μ T f 1) :
    integrated μ T f q z / integrated μ T f q 1 =
      structural μ T f z / structural μ T f 1 := by
  have hp : 0 < ∏ t ∈ range T, q t := prod_pos hq
  rw [factorization,factorization]
  field_simp

theorem separateMaxima {A B : Type} (s : A → ℝ) (q : B → ℝ)
    (hs : ∀ a, 0 < s a) (hq : ∀ b, 0 < q b) (a : A) (b : B) :
    (∀ i j, s i * q j ≤ s a * q b) ↔ (∀ i, s i ≤ s a) ∧ (∀ j, q j ≤ q b) := by
  constructor
  · intro h
    exact ⟨fun i => le_of_mul_le_mul_right (h i b) (hq b),
      fun j => le_of_mul_le_mul_left (h a j) (hs a)⟩
  · rintro ⟨h,k⟩ i j
    exact mul_le_mul (h i) (k j) (hq j).le (hs a).le

/-- Y₁ is a fair bit. X₂ copies it with probability 3/4. Conditioning on the
realized future covariate changes the law of the earlier outcome. -/
def copyLaw (y x : Bool) : ℝ := (1/2) * (if x = y then 3/4 else 1/4)

theorem futureCovariate :
    (∑ x, copyLaw true x) = 1/2 ∧
    copyLaw true true / (∑ y, copyLaw y true) = 3/4 := by
  norm_num [copyLaw,Fintype.sum_bool]

end
end CausalEconometrics.DynamicDID
