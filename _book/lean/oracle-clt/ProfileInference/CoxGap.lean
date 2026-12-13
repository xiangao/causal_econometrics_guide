import ProfileInference.CoxPointwise

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.Cox
noncomputable section

open Influence ATT
namespace Design
variable {J Z Ω : Type} [Fintype J] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Z} {μ : Measure Ω}
  {D : Design Z J} {τ : ℝ} {U : ℕ → Ω → Z}

theorem strict {f g : Z → ℝ} (i : Integrable f P) (j : Integrable g P)
    (h : ∀ a, f a ≤ g a) (p : 0 < P {a | f a < g a}) :
    (∫ a, f a ∂P) < ∫ a, g a ∂P := by
  rw [← sub_pos,← integral_sub j i]
  have l : 0 ≤ g-f := fun a => sub_nonneg.mpr (h a)
  change 0 < ∫ a, (g-f) a ∂P
  rw [integral_pos_iff_support_of_nonneg l (j.sub i)]
  exact p.trans_le (measure_mono (fun a ha => (sub_pos.mpr ha).ne'))

def Full (D : Design Z J) (P : Measure Z) (τ : ℝ) :=
  ∀ d : J → ℝ, d ≠ 0 → ∀ v, 0 < P {a | τ ≤ D.y a ∧ lin (D.x a) d ≠ v}

namespace Regular
variable (h : D.Regular P τ)
include h
theorem tiltedInt (b d : J → ℝ) (t : ℝ) :
    Integrable (fun a => D.active b t a * lin (D.x a) d) P := by
  have m : Measurable (D.active b t) := Measurable.ite (measurableSet_le measurable_const h.my)
    (h.massMeas _) measurable_const
  apply ((h.tilted b).mul_const (dist d 0)).mono'
    (m.mul (h.linMeas d)).aestronglyMeasurable
  filter_upwards with a
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,burden,mul_assoc]
  apply mul_le_mul _ _ (abs_nonneg _) (exp_pos _).le
  · unfold active mass
    split
    · rw [abs_of_pos (exp_pos _)]
    rw [abs_zero];exact (exp_pos _).le
  simpa [lin] using lip (D.x a) 0 d

/-- Strict expected log partial likelihood loss within a risk set.
A nonconstant predictor shift among those followed to τ suffices. -/
theorem gap (rank : D.Full P τ) (b c : J → ℝ) (ne : c ≠ b)
    {t : ℝ} (ht : t ≤ τ) :
    (∫ a, D.active b t a * lin (D.x a) (c-b) ∂P) <
      D.risk P b t * (log (D.risk P c t) - log (D.risk P b t)) := by
  let v := log (D.risk P c t) - log (D.risk P b t)
  let d := c-b
  have tilt (a) : D.active c t a = D.active b t a * exp (lin (D.x a) d) := by
    simp only [active,mass,d,delta]
    split
    · rw [← exp_add]; congr 1; ring
    simp
  have l : (∫ a, D.active b t a * lin (D.x a) d + D.active b t a * (1-v) ∂P) <
      ∫ a, D.active c t a * exp (-v) ∂P := by
    apply strict ((h.tiltedInt b d t).add ((h.activeInt b t).mul_const _))
      ((h.activeInt c t).mul_const _)
    · intro a
      rw [tilt]
      apply supportRow
      unfold active mass
      split <;> positivity
    apply (rank d (sub_ne_zero.mpr ne) v).trans_le
    apply measure_mono
    intro a ha
    simp only [Set.mem_ofPred_eq,tilt]
    apply supportStrict _ ha.2
    rw [active,ite_eq_left (ht.trans ha.1)]
    exact exp_pos _
  rw [integral_add (h.tiltedInt b d t) ((h.activeInt b t).mul_const _),
    integral_mul_const,integral_mul_const] at l
  have eq : D.risk P c t * exp (-v) = D.risk P b t :=
    ratio ((h.lastPos b).trans_le (h.anti b ht)) ((h.lastPos c).trans_le (h.anti c ht))
  unfold risk at eq
  rw [eq] at l
  change _ < (∫ a, D.active b t a ∂P) * v
  unfold d at l
  linarith

end Regular
end Design

end
end CausalEconometrics.Cox
