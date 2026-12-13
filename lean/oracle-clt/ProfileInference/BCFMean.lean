import ProfileInference.BCFDensity

open MeasureTheory ProbabilityTheory Matrix
namespace CausalEconometrics.BCF
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] (X : Matrix I J ℝ)

def posteriorMean (y : I → ℝ) (c : J → ℝ) :=
  (∫ z, (c ⬝ᵥ z) * density X y z) / ∫ z, density X y z

/-- Reflection about the solution of the normal equations pairs
opposite deviations at identical posterior density. -/
theorem gaussianMean (y : I → ℝ) (c : J → ℝ) :
    posteriorMean X y c = c ⬝ᵥ center X y := by
  let m := center X y
  let g := fun z => (c ⬝ᵥ z) * density X y z
  have h := integral_sub_left_eq_self g volume (m + m)
  have e (z) : g (m + m - z) = (2 * (c ⬝ᵥ m)) * density X y z - g z := by
    unfold g
    rw [show density X y (m + m - z) = density X y z by unfold density; rw [reflection]]
    rw [dotProduct_sub,dotProduct_add]
    ring
  simp_rw [e] at h
  rw [integral_sub ((finiteMass X y).const_mul _) (finiteContrast X y c),integral_const_mul] at h
  rw [posteriorMean,div_eq_iff (positiveMass X y).ne']
  change (∫ z, g z) = (c ⬝ᵥ m) * ∫ z, density X y z
  linarith

theorem response (c : J → ℝ) (y : I → ℝ) :
    posteriorMean X y c = weights X c ⬝ᵥ y := by rw [gaussianMean,dual]

theorem prognosticShift (c : J → ℝ) (y h : I → ℝ) :
    posteriorMean X (y + h) c - posteriorMean X y c = weights X c ⬝ᵥ h := by
  rw [response,response,dotProduct_add,add_sub_cancel_left]

theorem noShift (c : J → ℝ) (y h : I → ℝ) :
    posteriorMean X (y + h) c = posteriorMean X y c ↔ weights X c ⬝ᵥ h = 0 := by
  rw [← prognosticShift X c y,sub_eq_zero]

theorem noShiftOnSpan {A : Type} [Fintype A] (c : J → ℝ) (y : I → ℝ) (U : Matrix I A ℝ) :
    (∀ v, posteriorMean X (y + U *ᵥ v) c = posteriorMean X y c) ↔
      Uᵀ *ᵥ weights X c = 0 := by
  simp_rw [noShift,adjointDot]
  constructor
  · intro h
    classical
    ext a
    simpa using h (Pi.single a 1)
  intro h v
  rw [h,zero_dotProduct]

theorem biasSplit (c : J → ℝ) (baseline signal noise : I → ℝ) (truth : ℝ) :
    posteriorMean X (baseline + signal + noise) c - truth =
      weights X c ⬝ᵥ baseline + (weights X c ⬝ᵥ signal - truth) + weights X c ⬝ᵥ noise := by
  rw [response,dotProduct_add,dotProduct_add]
  ring

omit [DecidableEq J] in
theorem meanNoise {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (w : I → ℝ)
    (e : I → Ω → ℝ) (hi : ∀ i, Integrable (e i) P) (hz : ∀ i, ∫ x, e i x ∂P = 0) :
    ∫ x, w ⬝ᵥ (fun i => e i x) ∂P = 0 := by
  unfold dotProduct
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (w i))]
  simp [integral_const_mul,hz]

end
end CausalEconometrics.BCF
