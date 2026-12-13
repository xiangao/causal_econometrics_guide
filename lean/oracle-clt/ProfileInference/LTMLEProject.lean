import ProfileInference.LTMLEOracle
import ProfileInference.PathInformation

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.LTMLE
noncomputable section

open Efficiency

/-- Integrate out the last noise, then the second decision, the
intermediate shock, and the first decision, respectively. -/
def post (f : Record → ℝ) (h : History) := ∫ e, f (h,e) ∂normal
abbrev Prefix := Covariates × Bool
def prior (f : Record → ℝ) (p : Prefix) :=
  ∑ b : Bool, action b (L p.2 p.1) * post f (p.1,p.2,b)
abbrev Start := ℝ × Bool
def after (f : Record → ℝ) (p : Start) := ∫ v, prior f ((p.1,v),p.2) ∂normal
def before (f : Record → ℝ) (x : ℝ) :=
  ∑ a : Bool, action a x * after f (x,a)

variable {Z : Type} [MeasurableSpace Z] {f : Record → ℝ}

theorem average {g : Z × ℝ → ℝ} (h : Test g) :
    Test (fun z => ∫ v, g (z,v) ∂normal) := by
  obtain ⟨M,p,b⟩ := h.bound
  refine ⟨h.meas.stronglyMeasurable.integral_prod_right'.measurable,M,p,fun z => ?_⟩
  simpa using norm_integral_le_of_norm_le_const (μ := normal) (f := fun v => g (z,v))
    (C := M) (Eventually.of_forall (fun v => by simpa using b (z,v)))

theorem combine {u : Z → ℝ} (hu : Measurable u) (g : Bool → Z → ℝ)
    (h : ∀ b, Test (g b)) : Test (fun z => ∑ b : Bool, action b (u z)*g b z) := by
  have i (b : Bool) : Test (fun z => action b (u z)) := by
    apply testUnit (actionMeas measurable_const hu)
    intro z
    refine ⟨(pos _ _).le,?_⟩
    cases b
    · exact sub_le_self _ (sigmoid_pos _).le
    exact (sigmoid_lt_one _).le
  simp only [Fintype.sum_bool]
  have a := ((i true).mul (h true)).sub ((testConst (-1)).mul ((i false).mul (h false)))
  simpa using a

theorem postTest (h : Test f) : Test (post f) := average h

theorem priorTest (h : Test f) : Test (prior f) := by
  have v : Measurable value := measurable_of_finite _
  exact combine (u := fun p : Prefix => L p.2 p.1) (by unfold L; fun_prop)
    (fun b p => post f (p.1,p.2,b)) (fun b => (postTest h).comp (by fun_prop))

theorem afterTest (h : Test f) : Test (after f) :=
  average ((priorTest h).comp (x := fun z : Start × ℝ => ((z.1.1,z.2),z.1.2)) (by fun_prop))

theorem beforeTest (h : Test f) : Test (before f) :=
  combine measurable_id (fun a x => after f (x,a))
    (fun _ => (afterTest h).comp (by fun_prop))

end
end CausalEconometrics.LTMLE
