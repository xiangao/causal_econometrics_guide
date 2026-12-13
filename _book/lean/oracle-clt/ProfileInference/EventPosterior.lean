import ProfileInference.EventLikelihood

namespace CausalEconometrics.DynamicDID
noncomputable section
open Finset Filter
open scoped Topology

/- At a fixed history, m is the joint mass of history and latent type.
f is the next outcome law conditional on type, history and the new covariate.
q is the common conditional law of the covariate. -/
variable {L X Y : Type} [Fintype L]

def nextMass (m : L → ℝ) (f : L → X → Y → ℝ) (q : X → ℝ) (x : X) (y : Y) :=
  ∑ l, m l * q x * f l x y

theorem marginalize [Fintype Y] (m : L → ℝ) (f : L → X → Y → ℝ) (q : X → ℝ)
    (hf : ∀ l x, ∑ y, f l x y = 1) (x : X) :
    ∑ y, nextMass m f q x y = (∑ l, m l) * q x := by
  unfold nextMass
  rw [sum_comm,sum_mul]
  simp only [← mul_sum,hf,mul_one]

theorem identifyAdjustment [Fintype X] [Fintype Y] (m : L → ℝ) (f : L → X → Y → ℝ) (q : X → ℝ)
    (hf : ∀ l x, ∑ y, f l x y = 1) (hq : ∑ x, q x = 1)
    (hm : 0 < ∑ l, m l) (x : X) :
    (∑ y, nextMass m f q x y) / (∑ a, ∑ y, nextMass m f q a y) = q x := by
  simp_rw [marginalize m f q hf]
  rw [← mul_sum,hq,mul_one]
  field_simp

theorem updateType (m : L → ℝ) (f : L → X → Y → ℝ) (q : X → ℝ)
    (x : X) (y : Y) (l : L) (hq : 0 < q x) (hy : 0 < nextMass m f q x y) :
    m l * q x * f l x y / nextMass m f q x y =
      m l * f l x y / (∑ a, m a * f a x y) := by
  have h : nextMass m f q x y = q x * ∑ a, m a * f a x y := by
    rw [nextMass,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h] at hy ⊢
  have hd : 0 < ∑ a, m a * f a x y := pos_of_mul_pos_right hy hq.le
  field_simp

end
end CausalEconometrics.DynamicDID
