import ProfileInference.BCFGram

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] (X : Matrix I J ℝ) (y : I → ℝ)

/-- Unnormalized posterior with independent N(0,1) coefficients
and independent N(0,1) errors in standardized units. -/
def density (z : J → ℝ) := Real.exp (-loss X y z / 2)
def envelope (z : J → ℝ) := ∏ j, Real.exp (-(1/2 : ℝ) * z j ^ 2)

theorem bound (z : J → ℝ) : density X y z ≤ envelope z := by
  unfold envelope density loss
  rw [← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
  have h (r : I → ℝ) : 0 ≤ r ⬝ᵥ r :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
  simp only [sq,dotProduct]
  linarith [show 0 ≤ ∑ i, (y - X *ᵥ z) i * (y - X *ᵥ z) i from h _]

@[fun_prop]
theorem continuousDensity : Continuous (density X y) := by
  unfold density loss dotProduct mulVec
  simp only [dotProduct]
  fun_prop

theorem finiteMass : Integrable (density X y) := by
  have g : Integrable (envelope (J := J)) :=
    Integrable.fintype_prod (f := fun _ : J => fun a : ℝ => Real.exp (-(1/2 : ℝ) * a^2))
      fun _ => integrable_exp_neg_mul_sq (by norm_num)
  refine g.mono' (continuousDensity X y).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (show 0 < density X y z from Real.exp_pos _)]
  exact bound X y z

theorem positiveMass : 0 < ∫ z, density X y z :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) (continuousDensity X y) (finiteMass X y)
    (fun _ => (Real.exp_pos _).le) (Real.exp_ne_zero _)

theorem finiteCoordinate (k : J) : Integrable (fun z => z k * density X y z) := by
  classical
  let f := fun j (a : ℝ) => (if j = k then a else 1) * Real.exp (-(1/2 : ℝ) * a^2)
  have hf (j) : Integrable (f j) := by
    by_cases e : j = k
    · simpa [f,e] using integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
    simpa [f,e] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1/2)
  have g : Integrable (fun z => z k * envelope z) := by
    simpa only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,envelope,volume_pi] using
      (Integrable.fintype_prod (μ := fun _ => volume) hf)
  refine g.mono (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
  rw [norm_mul,norm_mul,Real.norm_eq_abs (density X y z),Real.norm_eq_abs (envelope z),abs_of_pos (show 0 < density X y z from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((bound X y z).trans (le_abs_self _)) (norm_nonneg _)

theorem finiteContrast (c : J → ℝ) : Integrable (fun z => (c ⬝ᵥ z) * density X y z) := by
  simp only [dotProduct,Finset.sum_mul,mul_assoc]
  exact integrable_finsetSum _ fun j _ => (finiteCoordinate X y j).const_mul (c j)

end
end CausalEconometrics.BCF
