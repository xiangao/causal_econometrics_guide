import ProfileInference.SpatialLaw

namespace CausalEconometrics.Spatial
noncomputable section
open Finset Filter
open scoped Topology

/-- One cohort and date, restricted to C = c or C > t.
The indicator atG records the chosen exposure at the post date. -/
structure Cell (I : Type) where
  W : I → Bool
  atG : I → Bool
  pre : I → ℝ
  post : I → ℝ

namespace Cell
variable {I : Type} (D : Cell I)

def change := D.post - D.pre
def arm (p : I → ℝ) (w : Bool) := part p D.W w
def joint (p : I → ℝ) (w : Bool) := part (D.arm p w) D.atG true

theorem hit {p : I → ℝ} {w : Bool} {i : I} (h : D.joint p w i ≠ 0) :
    D.W i = w ∧ D.atG i = true ∧ p i ≠ 0 := by
  obtain ⟨g,k⟩ := support h
  exact ⟨(support k).1,g,(support k).2⟩

theorem jointNonneg {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (w : Bool) (i : I) :
    0 ≤ D.joint p w i := by
  simp only [joint,arm,part]
  split_ifs <;> first | exact hp i | exact le_rfl

variable [Fintype I] (p : I → ℝ)

def cohort := total (D.arm p true) / total p
def exposure (w : Bool) := total (D.joint p w) / total (D.arm p w)
def chance (w : Bool) := total (D.joint p w) / total p
def regression (w : Bool) := avg (D.joint p w) D.change

structure Overlap : Prop where
  nonneg : ∀ i, 0 ≤ p i
  mass : 0 < total p
  positive : ∀ w, 0 < total (D.joint p w)

variable {D p}
theorem Overlap.armPos (h : D.Overlap p) (w : Bool) : 0 < total (D.arm p w) := by
  refine (h.positive w).trans_le (sum_le_sum fun i _ => ?_)
  simp only [joint,arm,part]
  split_ifs <;> first | exact h.nonneg i | exact le_rfl

theorem Overlap.chancePos (h : D.Overlap p) (w : Bool) : 0 < D.chance p w :=
  div_pos (h.positive w) h.mass

theorem controlMass (D : Cell I) (p : I → ℝ) :
    total (D.arm p false) = total p - total (D.arm p true) := by
  rw [eq_sub_iff_add_eq,total,total,total,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases h : D.W i <;> simp [arm,part,h]

theorem factor (h : D.Overlap p) (w : Bool) :
    D.chance p w = (if w then D.cohort p else 1-D.cohort p) * D.exposure p w := by
  have e : (if w then D.cohort p else 1-D.cohort p) = total (D.arm p w) / total p := by
    cases w
    · simp only [Bool.false_eq_true,ite_false,cohort,controlMass,sub_div,div_self h.mass.ne']
    rfl
  rw [e,exposure,chance]
  field_simp [(h.armPos w).ne',h.mass.ne']

end Cell

end
end CausalEconometrics.Spatial
