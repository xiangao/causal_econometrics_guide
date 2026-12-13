import ProfileInference.KMWeibull

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

variable {P : Measure ℝ} [IsProbabilityMeasure P]

/-- Negative covariance of opposing functions of one scalar. -/
theorem opposed {w s : ℝ → ℝ} (i : Integrable w P) (j : Integrable s P)
    (k : Integrable (fun x => w x*s x) P) (a : Monotone w) (b : Antitone s) :
    (∫ x, w x*s x ∂P) ≤ (∫ x, w x ∂P)*(∫ x, s x ∂P) := by
  have e (y : ℝ) :
      (∫ x, w x*s x ∂P)+w y*s y ≤ (∫ x, w x ∂P)*s y + w y*(∫ x, s x ∂P) := by
    have h := integral_mono (k.add (integrable_const (w y*s y)))
      ((i.mul_const (s y)).add (j.const_mul (w y))) (by
        intro x
        simp only [Pi.add_apply]
        rcases le_total x y with u|u
        · nlinarith [mul_nonneg (sub_nonneg.mpr (a u)) (sub_nonneg.mpr (b u))]
        nlinarith [mul_nonneg (sub_nonneg.mpr (a u)) (sub_nonneg.mpr (b u))])
    rw [integral_add' k (integrable_const _),integral_add' (i.mul_const _) (j.const_mul _),
      integral_mul_const,integral_const_mul] at h
    simpa only [integral_mul_const,integral_const,probReal_univ,one_smul] using h
  have h := integral_mono ((integrable_const (∫ x, w x*s x ∂P)).add k)
    ((j.const_mul (∫ x, w x ∂P)).add (i.mul_const (∫ x, s x ∂P))) e
  rw [integral_add' (integrable_const _) k,integral_add' (j.const_mul _) (i.mul_const _),
    integral_const_mul,integral_mul_const] at h
  simp at h
  linarith

def avg (P : Measure ℝ) (f : ℝ → Bool → ℝ) :=
  ((∫ x, f x false ∂P) + ∫ x, f x true ∂P)/2

def meanUnder (P : Measure ℝ) (w s : ℝ → Bool → ℝ) :=
  avg P (fun x b => w x b*s x b) / avg P w

def Decreasing (f : ℝ → Bool → ℝ) :=
  (∀ b, Antitone (fun x => f x b)) ∧ ∀ x, f x true ≤ f x false

def Increasing (f : ℝ → Bool → ℝ) :=
  (∀ b, Monotone (fun x => f x b)) ∧ ∀ x, f x false ≤ f x true

def UnitRange (f : ℝ → Bool → ℝ) := ∀ x b, 0 < f x b ∧ f x b ≤ 1

theorem unitInt {f : ℝ → Bool → ℝ} {b : Bool} (m : Measurable (fun x => f x b))
    (r : UnitRange f) : Integrable (fun x => f x b) P := by
  apply Integrable.of_bound m.aestronglyMeasurable 1
  filter_upwards with x
  rw [Real.norm_of_nonneg (r x b).1.le]
  exact (r x b).2

end
end CausalEconometrics.KM
