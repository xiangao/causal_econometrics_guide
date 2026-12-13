import OracleCLT

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace
namespace CausalEconometrics.PoissonCF
noncomputable section

/-- Conditional law of binary D minus a possibly misspecified fitted index t. -/
def arm (p t : ℝ) (f : ℝ → ℝ) := (1-p)*f (-t) + p*f (1-t)

theorem moments (p t : ℝ) :
    arm p t id = p-t ∧
    arm p t (fun v => (v-(p-t))^2) = p*(1-p) ∧
    arm p t (fun v => (v-(p-t))^3) = p*(1-p)*(1-2*p) := by
  simp only [arm,id]
  constructor
  · ring
  constructor <;> ring

theorem coincident {p t q s : ℝ} :
    (∀ f, arm p t f = arm q s f) ↔
      p-t = q-s ∧ (p = q ∨ (p*(1-p) = 0 ∧ q*(1-q) = 0)) := by
  constructor
  · intro e
    have a := (moments p t).1.symm.trans ((e id).trans (moments q s).1)
    have b := (moments p t).2.1
    have c := (moments p t).2.2
    rw [e,a,(moments q s).2.1] at b
    rw [e,a,(moments q s).2.2,b] at c
    refine ⟨a,?_⟩
    by_cases h : p*(1-p) = 0
    · exact Or.inr ⟨h,b.trans h⟩
    · left
      linarith [mul_left_cancel₀ h c]
  · rintro ⟨a,h|⟨u,v⟩⟩ f
    · have : t = s := by linarith
      rw [h,this]
    · rw [mul_eq_zero,sub_eq_zero] at u v
      rcases u with u|u <;> rcases v with v|v <;>
        subst p <;> subst q <;> simp [arm] <;> congr 1 <;> linarith

theorem overlap {p t q s : ℝ} (lo : 0 < p) (hi : p < 1) :
    (∀ f, arm p t f = arm q s f) ↔ p = q ∧ t = s := by
  rw [coincident]
  have h := mul_pos lo (sub_pos.mpr hi)
  constructor
  · rintro ⟨a,u|u⟩
    · exact ⟨u,by linarith⟩
    · exact (h.ne' u.1).elim
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,Or.inl rfl⟩

theorem deterministic (f : ℝ → ℝ) : arm 0 0 f = arm 1 1 f := by simp [arm]

/-- D = Z + B, where Z and B are independent fair bits. -/
def shifted (z : ℝ) (f : ℝ → ℝ) :=
  (f (z-(z+1/2)) + f (z+1-(z+1/2)))/2

theorem countShift (f : ℝ → ℝ) :
    shifted 0 f = shifted 1 f ∧ shifted 0 id = 0 ∧
      shifted 0 (fun v => v^2) = 1/4 ∧
      ((1+2)/2 - (0+1)/2 : ℝ) = 1 := by
  norm_num [shifted]

end
end CausalEconometrics.PoissonCF
