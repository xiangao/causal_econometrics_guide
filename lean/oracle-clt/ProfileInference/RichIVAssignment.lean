import ProfileInference.BinaryIVRegression
import ProfileInference.ControlIVPopulation

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ}

def choose (Z : Ω → Bool) (f : Bool → Ω → ℝ) (ω : Ω) := f (Z ω) ω

/-- The latent sigma field contains X and all potential responses.
The probability p is a function of X only in the applications below. -/
structure Assignment (P : Measure Ω) (m : MeasurableSpace Ω) (Z : Ω → Bool)
    (p : Ω → ℝ) : Prop where
  sub : m ≤ m₀
  mz : Measurable[m₀] Z
  mp : Measurable[m] p
  overlap : ∀ᵐ ω ∂P, 0 < p ω ∧ p ω < 1
  random : P[bit ∘ Z | m] =ᵐ[P] p

namespace Assignment
variable (a : Assignment P m Z p)
include a

theorem pBound : ∀ᵐ ω ∂P, ‖p ω‖ ≤ 1 := by
  filter_upwards [a.overlap] with ω h
  simpa [Real.norm_eq_abs,abs_of_pos h.1] using h.2.le

theorem pMeas : Measurable p := a.mp.mono a.sub le_rfl

theorem zMult {g : Ω → ℝ} (ig : Integrable g P) : Integrable (g * (bit ∘ Z)) P := by
  have e : g * (bit ∘ Z) = {ω | Z ω = true}.indicator g := by
    funext ω
    cases h : Z ω <;> simp [bit,Set.indicator,h]
  rw [e]
  exact ig.indicator (onArm a.mz true)

theorem pMult {g : Ω → ℝ} (ig : Integrable g P) : Integrable (g * p) P := by
  rw [mul_comm]
  exact ig.bdd_mul a.pMeas.aestronglyMeasurable a.pBound

variable [IsProbabilityMeasure P]

theorem armOne {g : Ω → ℝ} (mg : Measurable[m] g) (ig : Integrable g P) :
    (∫ ω, (g * (bit ∘ Z)) ω ∂P) = ∫ ω, (g * p) ω ∂P := by
  have eq := condExp_mul_of_stronglyMeasurable_left mg.stronglyMeasurable
    (a.zMult ig) ((bitL2 a.mz).integrable (by norm_num))
  rw [← integral_condExp a.sub (f := g * (bit ∘ Z))]
  apply integral_congr_ae
  filter_upwards [eq,a.random] with ω h r
  rw [h,Pi.mul_apply,r,Pi.mul_apply]

theorem mixture (f : Bool → Ω → ℝ) (mf : ∀ z, Measurable[m] (f z))
    (hf : ∀ z, Integrable (f z) P) :
    (∫ ω, choose Z f ω ∂P) =
      ∫ ω, p ω * f true ω + (1-p ω) * f false ω ∂P := by
  let g := f true - f false
  have mg : Measurable[m] g := (mf true).sub (mf false)
  have ig : Integrable g P := (hf true).sub (hf false)
  have e : choose Z f = fun ω => f false ω + (g * (bit ∘ Z)) ω := by
    funext ω
    cases h : Z ω <;> simp [choose,h,g,bit]
  rw [e,integral_add (hf false) (a.zMult ig),a.armOne mg ig,
    ← integral_add (hf false) (a.pMult ig)]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [g,Pi.mul_apply,Pi.sub_apply]
  ring

theorem baseline {q b : Ω → ℝ} (mq : Measurable[m] q) (mb : Measurable[m] b)
    (iq : MemLp q 2 P) (ib : MemLp b 2 P) :
    (∫ ω, (bit (Z ω) - q ω) * b ω ∂P) = ∫ ω, (p ω - q ω) * b ω ∂P := by
  let f := fun z ω => (bit z - q ω) * b ω
  have eq := a.mixture f (fun _ => (measurable_const.sub mq).mul mb)
    (fun z => ((memLp_const (bit z)).sub iq).integrable_mul ib)
  refine eq.trans (integral_congr_ae ?_)
  filter_upwards with ω
  simp [f,bit]
  ring

end Assignment

end
end CausalEconometrics.RichIV
