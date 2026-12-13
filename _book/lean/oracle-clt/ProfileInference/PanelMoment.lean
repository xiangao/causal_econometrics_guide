import ProfileInference.PanelAssignment

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Panel
open ATT Influence
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {p : ℝ} {W : Fin n → Ω → ℝ}

def response (W : Fin n → Ω → ℝ) (b τ : Fin n → ℝ) (ε : Fin n → Ω → ℝ)
    (i : Fin n) (t : Ω) := b i + W i t*τ i + ε i t

def varianceAt (n : ℕ) (p : ℝ) := p*(1-p)*(1-1/(n:ℝ))

def localSlope (τ : Fin n → ℝ) (i : Fin n) :=
  bar τ + ((n:ℝ)-2)/((n:ℝ)-1)*within τ i

omit [IsProbabilityMeasure P] in
theorem centerIntegral (g : Ω → ℝ) (Y : Fin n → Ω → ℝ) (i : Fin n)
    (int : ∀ j, Integrable (fun t => g t * Y j t) P) :
    ∫ t, g t * dm Y i t ∂P = within (fun j => ∫ t, g t * Y j t ∂P) i := by
  simp only [dm,within,bar,mul_sub,← mul_div_assoc,Finset.mul_sum]
  erw [integral_sub (int i) ((integrable_finsetSum Finset.univ
    (fun j _ => int j)).div_const (n:ℝ)),integral_div,integral_finsetSum _ (fun j _ => int j)]

namespace Assignment
variable (H : Assignment P W p)
include H

theorem dmSquare (i : Fin n) : ∫ t, (dm W i t)^2 ∂P = varianceAt n p := by
  have hn := Nat.zero_lt_of_lt i.isLt
  simp_rw [sq]
  rw [centerIntegral _ W i (H.mixedInt i)]
  simp [within,bar,H.mixed,Finset.sum_sub_distrib,varianceAt]
  field_simp
  ring

theorem signal (τ : Fin n → ℝ) (i : Fin n) (hn : 1 < n) :
    within (fun j => (∫ t, dm W i t * W j t ∂P)*τ j) i =
      varianceAt n p * localSlope τ i := by
  have h : (1:ℝ) < n := by exact_mod_cast hn
  have d := sub_pos.mpr h
  simp only [within,localSlope,bar,varianceAt,H.mixed,sub_mul,ite_mul,zero_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  field_simp
  ring

theorem outcome (b τ : Fin n → ℝ) (ε : Fin n → Ω → ℝ) (i : Fin n) (hn : 1 < n)
    (int : ∀ j, Integrable (fun t => dm W i t*ε j t) P)
    (ortho : ∀ j, ∫ t, dm W i t*ε j t ∂P = 0) :
    ∫ t, dm W i t * dm (response W b τ ε) i t ∂P =
      varianceAt n p * localSlope τ i := by
  have eq (j) (t) : dm W i t * response W b τ ε j t =
      dm W i t*b j + dm W i t*W j t*τ j + dm W i t*ε j t := by unfold response; ring
  have a (j) := (H.dmInt i).mul_const (b j)
  have c (j) := (H.mixedInt i j).mul_const (τ j)
  have r (j) : Integrable (fun t => dm W i t * response W b τ ε j t) P := by
    simp_rw [eq]
    exact ((a j).add (c j)).add (int j)
  have e (j) : (∫ t, dm W i t * response W b τ ε j t ∂P) =
      (∫ t, dm W i t * W j t ∂P)*τ j := by
    simp_rw [eq]
    erw [integral_add ((a j).add (c j)) (int j),integral_add (a j) (c j),
      integral_mul_const,integral_mul_const,H.zero,ortho,zero_mul,zero_add,add_zero]
  rw [centerIntegral _ _ _ r]
  simp_rw [e]
  exact H.signal τ i hn

end Assignment

end
end CausalEconometrics.Panel
