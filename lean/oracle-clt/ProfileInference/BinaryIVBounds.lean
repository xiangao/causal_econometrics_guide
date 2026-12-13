import ProfileInference.BinaryIVRegression

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

namespace Trial
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (D : Trial Ω)

def bounded (P : Measure Ω) := ∀ d, ∀ᵐ ω ∂P, D.Y d ω ∈ Set.Icc (0:ℝ) 1

def bottom (d : Bool) (y : ℝ) := if d then y else 0
def top (d : Bool) (y : ℝ) := if d then 1 else y

def lower (P : Measure Ω) :=
  arm P D.Z true (D.value bottom) - arm P D.Z false (D.value top)
def width (P : Measure Ω) := 1 - contrast P D.Z D.received
def ate (P : Measure Ω) := ∫ ω, D.gain ω ∂P
def base (ω : Ω) := D.response bottom true ω - D.response top false ω
def room (ω : Ω) := 1 - (bit (D.W true ω) - bit (D.W false ω))

theorem mBottom (d : Bool) : Measurable (bottom d) := by
  exact Measurable.ite (by simp) measurable_id measurable_const

theorem mTop (d : Bool) : Measurable (top d) := by
  exact Measurable.ite (by simp) measurable_const measurable_id

theorem gainRange (b : D.bounded P) :
    ∀ᵐ ω ∂P, D.base ω ≤ D.gain ω ∧ D.gain ω ≤ D.base ω + D.room ω := by
  filter_upwards [b false,b true] with ω h₀ h₁
  rw [Set.mem_Icc] at h₀ h₁
  cases e₀ : D.W false ω <;> cases e₁ : D.W true ω <;>
    simp [base,gain,room,response,top,bottom,bit,e₀,e₁] <;> constructor <;> linarith

variable [IsProbabilityMeasure P]

theorem boundedInt (h : D.Randomized P) (b : D.bounded P) (t : Bool) :
    Integrable (D.Y t) P := by
  apply Integrable.of_bound (h.my t).aestronglyMeasurable 1
  filter_upwards [b t] with ω ht
  simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2

theorem lowerMean (h : D.Randomized P) (b : D.bounded P) :
    Integrable D.base P ∧ (∫ ω, D.base ω ∂P) = D.lower P := by
  have i : Integrable (D.response bottom true) P := by
    apply integrableSelect (V := D.W true) (U := fun d ω => bottom d (D.Y d ω)) (h.mw true)
    rintro (_|_)
    · exact integrable_const 0
    · exact D.boundedInt h b true
  have j : Integrable (D.response top false) P := by
    apply integrableSelect (V := D.W false) (U := fun d ω => top d (D.Y d ω)) (h.mw false)
    rintro (_|_)
    · exact D.boundedInt h b false
    · exact integrable_const 1
  refine ⟨i.sub j,?_⟩
  unfold lower base
  rw [integral_sub i j,D.observedArm h _ _ mBottom,D.observedArm h _ _ mTop]

theorem widthMean (h : D.Randomized P) :
    Integrable D.room P ∧ (∫ ω, D.room ω ∂P) = D.width P := by
  have i (z : Bool) : Integrable (fun ω => bit (D.W z ω)) P :=
    (bitL2 (h.mw z)).integrable (by norm_num)
  have e (z : Bool) : arm P D.Z z D.received = ∫ ω, bit (D.W z ω) ∂P :=
    D.observedArm h z (fun d _ => bit d) (fun _ => measurable_const)
  refine ⟨(integrable_const _).sub ((i true).sub (i false)),?_⟩
  unfold room width contrast
  rw [integral_sub (integrable_const _) ((i true).sub' (i false)),
    integral_sub (i true) (i false),e,e]
  simp

theorem ateBounds (h : D.Randomized P) (b : D.bounded P) :
    D.ate P ∈ Set.Icc (D.lower P) (D.lower P + D.width P) := by
  obtain ⟨i,ei⟩ := D.lowerMean h b
  obtain ⟨j,ej⟩ := D.widthMean h
  have g : Integrable D.gain P := (D.boundedInt h b true).sub (D.boundedInt h b false)
  rw [Set.mem_Icc,← ei,← ej,← integral_add i j]
  exact ⟨integral_mono_ae i g ((D.gainRange b).mono fun _ hω => hω.1),
    integral_mono_ae g (i.add j) ((D.gainRange b).mono fun _ hω => hω.2)⟩

end Trial

end
end CausalEconometrics.BinaryIV
