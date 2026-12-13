import ProfileInference.MediationTail

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Mediation
noncomputable section

open Cox
namespace Logistic
variable {Ω J K : Type} [MeasurableSpace Ω] [Fintype J] [Fintype K] {P : Measure Ω}
  {W W₁ W₂ : Ω → ℝ} {X : Ω → J → ℝ} {Z : Ω → K → ℝ}


/-- For the two assignment models of med4, the absolute column sum
is bounded by the intercept, one treatment dummy and the two magnitudes.
Predictions for level zero use a sign reversal of all columns. -/
theorem finiteWeights (u : HasLaw W₁ (gaussianReal 0 1) P)
    (v : HasLaw W₂ (gaussianReal 0 1) P)
    (mx : ∀ j, Measurable (fun x => X x j)) (mz : ∀ k, Measurable (fun x => Z x k))
    (a : ∀ x, size (X x) ≤ 2+|W₁ x|+|W₂ x|)
    (b : ∀ x, size (Z x) ≤ 2+|W₁ x|+|W₂ x|) (r : J → ℝ) (s : K → ℝ) :
    Integrable (envelope X r * envelope Z s) P := by
  have me {D : Type} [Fintype D] {f : Ω → D → ℝ}
      (h : ∀ j, Measurable (fun x => f x j)) (c : D → ℝ) : Measurable (envelope f c) := by
    have l : Measurable (fun x => lin (f x) c) :=
      Finset.measurable_sum _ (fun j _ => (h j).mul_const _)
    have e : Measurable (fun x => size (f x)) :=
      Finset.measurable_sum _ (fun j _ => by simpa only [Real.norm_eq_abs] using (h j).norm)
    exact (l.neg.add e).exp.const_add _
  let t := max (1+dist r 0) (1+dist s 0)
  apply ((growth u v (2*t)).const_mul 4).mono' ((me mx r).mul (me mz s)).aestronglyMeasurable
  filter_upwards with x
  have p := major X r x (show 1+dist r 0 ≤ t from le_max_left _ _) (a x)
  have q := major Z s x (show 1+dist s 0 ≤ t from le_max_right _ _) (b x)
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (by unfold envelope;positivity :
    0 ≤ envelope X r x * envelope Z s x)]
  apply (mul_le_mul p q (by unfold envelope;positivity) (by positivity)).trans
  rw [show 2*t*(2+|W₁ x|+|W₂ x|) = t*(2+|W₁ x|+|W₂ x|)+t*(2+|W₁ x|+|W₂ x|) by ring,
    exp_add]
  exact le_of_eq (by ring)

end Logistic

end
end CausalEconometrics.Mediation
