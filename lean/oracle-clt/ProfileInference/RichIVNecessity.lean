import ProfileInference.RichIVSharp

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {x m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

/-- The intercept normal equation and covariate measurability are
sufficient for the sharp test. q need not take values in [0,1]. -/
structure Fit {Ω : Type} (x m : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → Bool) (p q : Ω → ℝ) : Prop where
  assignment : Assignment P m Z p
  sub : x ≤ m
  px : Measurable[x] p
  qx : Measurable[x] q
  finite : MemLp q 2 P
  intercept : (∫ ω, (p-q) ω ∂P) = 0

def Valid {Ω : Type} (s : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Bool) (q W : Ω → ℝ) (C : Set Ω)
    :=
  ∀ {Y g : Ω → ℝ} {r : Bool → Ω → ℝ}, Response P s Z C Y g r →
    MemLp g 2 P → ∀ l u : ℝ, (∀ᵐ ω ∂P.restrict C, g ω ∈ Set.Icc l u) →
      ratio P (residual Z q) W Y ∈ Set.Icc l u

namespace Fit
variable {q W : Ω → ℝ} (f : Fit x m P Z p q)
include f

theorem zeroEffect {b : Ω → ℝ} (hb : Bounded x b) :
    moment P (residual Z q) b = moment P (p-q) b :=
  f.assignment.baseline (f.qx.mono f.sub le_rfl) (hb.1.mono f.sub le_rfl)
    f.finite (hb.square (f.sub.trans f.assignment.sub))

theorem sharpNull (nz : moment P (residual Z q) W ≠ 0) :
    IsGreatest {t | ∃ b, Bounded x b ∧ t = |ratio P (residual Z q) W b|}
      (((∫ ω, |(p-q) ω| ∂P)/2) / |moment P (residual Z q) W|) := by
  have hd := f.assignment.pL2.sub f.finite
  have ht := thresholdBound (f.px.sub f.qx)
  constructor
  · refine ⟨threshold (p-q),ht,?_⟩
    rw [ratio,abs_div,f.zeroEffect ht,thresholdEq hd f.intercept,abs_of_nonneg
      (div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2))]
  · rintro t ⟨b,hb,rfl⟩
    rw [ratio,abs_div,f.zeroEffect hb]
    exact div_le_div_of_nonneg_right (halfL1 hd f.intercept
      ⟨hb.1.mono (f.sub.trans f.assignment.sub) le_rfl,hb.2⟩) (abs_pos.mpr nz).le

theorem necessary {C : Set Ω} (nz : moment P (residual Z q) W ≠ 0)
    (valid : Valid m P Z q W C) : p =ᵐ[P] q := by
  have hd := f.assignment.pL2.sub f.finite
  let b := threshold (p-q)
  have hb : Bounded x b := thresholdBound (f.px.sub f.qx)
  have y : Response P m Z C b (fun _ => 0) (fun _ => b) := by
    refine ⟨fun _ => hb.1.mono f.sub le_rfl,fun _ =>
      hb.square (f.sub.trans f.assignment.sub),rfl,?_⟩
    filter_upwards with ω
    simp [Set.indicator]
  have e := valid y (memLp_const 0) 0 0 (by simp)
  rw [Set.Icc_self,Set.mem_singleton_iff,ratio,f.zeroEffect hb,thresholdEq hd f.intercept,
    div_eq_zero_iff] at e
  exact (zeroL1 hd).mp (by linarith [e.resolve_right nz])

end Fit

end
end CausalEconometrics.RichIV
