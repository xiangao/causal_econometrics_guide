import ProfileInference.CountRate
import ProfileInference.CountCluster

namespace CausalEconometrics.NonlinearDID
noncomputable section
open Finset Real

namespace Shift
open MeasureTheory ProbabilityTheory

theorem sparseBound {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    expected b - expected a ≤ b - a := by
  have e (x : ℝ) (h : x ∈ Set.Icc a b) := expectedDerivative (ha.trans_le h.1)
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope expected rate hab
    (fun x h => (e x h).continuousAt.continuousWithinAt)
    (fun x h => e x (Set.Ioo_subset_Icc_self h))
  have p := ha.trans hu.1
  have k : rate u ≤ 1 := by
    apply le_of_mul_le_mul_left _ p
    linarith [(rateBounds p).2,add_one_le_exp (-u)]
  rwa [eq,div_le_one (sub_pos.mpr hab)] at k

theorem poissonLogGain (a b : NNReal) (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < b) :
    let gain := (∫ n : ℕ, log ((n : ℝ)+1) ∂poissonMeasure b) -
      (∫ n : ℕ, log ((n : ℝ)+1) ∂poissonMeasure a)
    0 < gain ∧ gain < log ((b : ℝ)/a) ∧ gain ≤ (b : ℝ)-a := by
  dsimp only
  rw [expectation,expectation,log_div (ha.trans hab).ne' ha.ne']
  exact ⟨(attenuation ha hab).1,(attenuation ha hab).2,sparseBound ha hab⟩

theorem treatedAverage {I : Type} [Fintype I] [Nonempty I] (w x : I → ℝ)
    (hw : ∀ i, 0 < w i) (norm : ∑ i, w i = 1) (hx : ∀ i, 0 < x i)
    {δ : ℝ} (hd : 0 < δ) :
    let gain := ∑ i, w i * (expected (x i*exp δ) - expected (x i))
    0 < gain ∧ gain < δ ∧ gain ≤ (∑ i, w i * x i) * (exp δ - 1) := by
  dsimp only
  refine ⟨sum_pos (fun i _ => mul_pos (hw i) (positiveShift (hx i) hd).1)
    univ_nonempty,?_,?_⟩
  · calc
      _ < ∑ i, w i * δ := sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        mul_lt_mul_of_pos_left (positiveShift (hx i) hd).2 (hw i)
      _ = _ := by rw [← sum_mul,norm,one_mul]
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc,mul_sub (x i),mul_one]
  exact mul_le_mul_of_nonneg_left (sparseBound (hx i)
    (lt_mul_of_one_lt_right (hx i) (one_lt_exp_iff.mpr hd))) (hw i).le

end Shift

end
end CausalEconometrics.NonlinearDID
