import ProfileInference.RichIVAssignment

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

def propensityVar (p : Ω → ℝ) (ω : Ω) := p ω * (1-p ω)
def residual (Z : Ω → Bool) (q : Ω → ℝ) (ω : Ω) := bit (Z ω) - q ω
def inverse (Z : Ω → Bool) (q : Ω → ℝ) (ω : Ω) :=
  if Z ω then 1/q ω else -(1/(1-q ω))
def moment (P : Measure Ω) (s Y : Ω → ℝ) := ∫ ω, s ω * Y ω ∂P
def ratio (P : Measure Ω) (s W Y : Ω → ℝ) := moment P s Y / moment P s W

/-- The difference between the assignment responses is zero outside C. -/
structure Response (P : Measure Ω) (m : MeasurableSpace Ω) (Z : Ω → Bool)
    (C : Set Ω) (Y g : Ω → ℝ) (r : Bool → Ω → ℝ) : Prop where
  meas : ∀ z, Measurable[m] (r z)
  square : ∀ z, MemLp (r z) 2 P
  observed : Y = choose Z r
  difference : ∀ᵐ ω ∂P, r true ω - r false ω = C.indicator g ω

namespace Assignment
variable (a : Assignment P m Z p)
include a

theorem pL2 : MemLp p 2 P :=
  MemLp.of_bound a.pMeas.aestronglyMeasurable 1 a.pBound

omit [IsProbabilityMeasure P] in
theorem variancePositive : ∀ᵐ ω ∂P, 0 < propensityVar p ω := by
  filter_upwards [a.overlap] with ω h
  exact mul_pos h.1 (sub_pos.mpr h.2)

theorem varianceInt : Integrable (propensityVar p) P :=
  a.pL2.integrable_mul ((memLp_const (1:ℝ)).sub a.pL2)

theorem relevant {C : Set Ω} (pos : 0 < P.real C) :
    0 < ∫ ω in C, propensityVar p ω ∂P := by
  have gt := ae_restrict_of_ae (s := C) a.variancePositive
  have nn : 0 ≤ᵐ[P.restrict C] propensityVar p := gt.mono (fun _ h => h.le)
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) ?_
  intro he
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn a.varianceInt.integrableOn).mp he.symm
  have empty : ∀ᵐ _ ∂P.restrict C, False := by
    filter_upwards [gt,eq] with ω h r
    exact h.ne' r
  have h : P C = 0 := by simpa [ae_iff] using empty
  simp [Measure.real,h] at pos

variable {C : Set Ω} {Y g : Ω → ℝ} {r : Bool → Ω → ℝ}

theorem richMoment (hc : MeasurableSet C) (y : Response P m Z C Y g r) :
    moment P (residual Z p) Y = ∫ ω in C, propensityVar p ω * g ω ∂P := by
  let f := fun z ω => (bit z - p ω) * r z ω
  have mix := a.mixture f (fun z => (measurable_const.sub a.mp).mul (y.meas z))
    (fun z => ((memLp_const (bit z)).sub a.pL2).integrable_mul (y.square z))
  rw [moment,y.observed,← integral_indicator hc]
  refine mix.trans (integral_congr_ae ?_)
  filter_upwards [y.difference] with ω hd
  rw [Set.indicator_mul_right,← hd]
  simp [propensityVar,f,bit]
  ring

theorem inverseMoment (hc : MeasurableSet C) (y : Response P m Z C Y g r)
    (ip : MemLp (fun ω => 1 / p ω) 2 P) (ic : MemLp (fun ω => 1 / (1-p ω)) 2 P) :
    moment P (inverse Z p) Y = ∫ ω in C, g ω ∂P := by
  let s := fun (z : Bool) ω => if z then 1 / p ω else -(1 / (1-p ω))
  have ms (z) : Measurable[m] (s z) := by
    cases z
    · exact (measurable_const.div (measurable_const.sub a.mp)).neg
    · exact measurable_const.div a.mp
  have ls (z) : MemLp (s z) 2 P := by
    cases z
    · exact ic.neg
    · exact ip
  have mix := a.mixture (fun z => s z * r z) (fun z => (ms z).mul (y.meas z))
    (fun z => (ls z).integrable_mul (y.square z))
  rw [moment,y.observed,← integral_indicator hc]
  refine mix.trans (integral_congr_ae ?_)
  filter_upwards [y.difference,a.overlap] with ω hd h
  rw [← hd]
  have h₀ := h.1.ne'
  have h₁ := (sub_pos.mpr h.2).ne'
  simp [s]
  field_simp
  ring

end Assignment

end
end CausalEconometrics.RichIV
