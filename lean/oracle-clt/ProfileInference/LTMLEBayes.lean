import ProfileInference.LTMLEResidual

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency
variable {s : Record → ℝ}

/-- Conditional mean likelihood ratios at all four histories. -/
theorem postTilt (h : Test s) (t : ℝ) (x : History) :
    post (tilt s t) x = tilt (post s) t x := by
  have i := (h.comp (x := fun e => (x,e)) (by fun_prop)).int (ν := normal)
  unfold post tilt
  rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul]
  simp

theorem priorTilt (h : Test s) (t : ℝ) (p : Prefix) :
    prior (tilt s t) p = tilt (prior s) t p := by
  simp only [prior,Fintype.sum_bool,postTilt h,tilt]
  simp [action]; ring

theorem afterTilt (h : Test s) (t : ℝ) (p : Start) :
    after (tilt s t) p = tilt (after s) t p := by
  have i := ((priorTest h).comp (x := fun v => ((p.1,v),p.2)) (by fun_prop)).int (ν := normal)
  unfold after
  simp_rw [priorTilt h,tilt]
  rw [integral_add (integrable_const _) (i.const_mul _),integral_const_mul]
  simp

theorem beforeTilt (h : Test s) (t : ℝ) (x : ℝ) :
    before (tilt s t) x = tilt (before s) t x := by
  simp only [before,Fintype.sum_bool,afterTilt h,tilt]
  simp [action]; ring

def step₀ (w : Record → ℝ) (p : Start) :=
  action p.2 p.1 * after w p / before w p.1
def step₁ (w : Record → ℝ) (x : History) :=
  action x.2.2 (L x.2.1 x.1) * post w x / prior w (x.1,x.2.1)

theorem undo {x y : ℝ} (a : ℝ) (hx : 0 < x) (hy : 0 < y) : a*x/y*(y/x) = a := by
  field_simp

theorem cancellation (h : Test s) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x : History,
      step₀ (tilt s t) (first x)*oneRatio s t (first x) = action x.2.1 x.1.1 ∧
      step₀ (tilt s t) (first x)*step₁ (tilt s t) x*twoRatio s t x = mass x := by
  filter_upwards [(beforeTest h).positive,(afterTest h).positive,(priorTest h).positive,
    (postTest h).positive] with t b a p q
  intro x
  have h₀ := b x.1.1
  have h₁ := a (first x)
  have h₂ := p (x.1,x.2.1)
  have h₃ := q x
  have e : step₀ (tilt s t) (first x)*oneRatio s t (first x) = action x.2.1 x.1.1 := by
    rw [step₀,afterTilt h,beforeTilt h,oneRatio,ratio]
    change action x.2.1 x.1.1 * tilt (after s) t (first x) / tilt (before s) t x.1.1 *
      (tilt (before s) t x.1.1 / tilt (after s) t (first x)) = _
    exact undo _ h₁ h₀
  refine ⟨e,?_⟩
  rw [twoRatio,mul_mul_mul_comm,e,step₁,postTilt h,priorTilt h,ratio,mass]
  exact congrArg (action x.2.1 x.1.1 * ·) (undo (action x.2.2 (L x.2.1 x.1)) h₃ h₂)

end
end CausalEconometrics.LTMLE
