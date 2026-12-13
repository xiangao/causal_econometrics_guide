import ProfileInference.RichIVCompliers

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.RichIV
noncomputable section

open CausalEconometrics.BinaryIV
variable {Ω : Type} {x m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {P : Measure Ω}
  {Z : Ω → Bool} {p : Ω → ℝ} [IsProbabilityMeasure P]

/-- Zero treatment effect, baseline depending only on the covariates. -/
def Bounded (x : MeasurableSpace Ω) (b : Ω → ℝ) :=
  Measurable[x] b ∧ ∀ ω, b ω ∈ Set.Icc (0:ℝ) 1

theorem Bounded.square {b : Ω → ℝ} (h : Bounded x b) (sub : x ≤ m₀) :
    MemLp b 2 P := by
  apply MemLp.of_bound (h.1.mono sub le_rfl).aestronglyMeasurable 1
  filter_upwards with ω
  simpa [Real.norm_eq_abs,abs_of_nonneg (h.2 ω).1] using (h.2 ω).2

def threshold (d : Ω → ℝ) (ω : Ω) := if 0 < d ω then (1:ℝ) else 0

omit m₀ in
theorem thresholdBound {d : Ω → ℝ} (md : Measurable[x] d) :
    Bounded x (threshold d) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const md)
    measurable_const measurable_const,?_⟩
  intro ω
  by_cases e : 0 < d ω <;> simp [threshold,e]

theorem halfL1 {d b : Ω → ℝ} (hd : MemLp d 2 P) (hd0 : (∫ ω, d ω ∂P) = 0)
    (hb : Bounded m₀ b) :
    |moment P d b| ≤ (∫ ω, |d ω| ∂P) / 2 := by
  have i := hd.integrable (by norm_num)
  have j : Integrable (fun ω => d ω * b ω) P := hd.integrable_mul (hb.square le_rfl)
  have h := abs_integral_le_integral_abs (μ := P)
    (f := fun ω => 2*(d ω * b ω) - d ω)
  have k : Integrable (fun ω => 2*(d ω * b ω) - d ω) P := (j.const_mul _).sub i
  have e : (fun ω => |2*(d ω * b ω) - d ω|) ≤ᵐ[P] (fun ω => |d ω|) := by
    filter_upwards with ω
    obtain ⟨l,u⟩ := hb.2 ω
    rw [show 2 * (d ω * b ω) - d ω = d ω * (2*b ω-1) by ring,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have t := h.trans (integral_mono_ae k.abs i.abs e)
  rw [integral_sub (j.const_mul _) i,integral_const_mul,hd0,sub_zero,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at t
  unfold moment
  linarith

theorem thresholdEq {d : Ω → ℝ} (hd : MemLp d 2 P) (hd0 : (∫ ω, d ω ∂P) = 0) :
    moment P d (threshold d) = (∫ ω, |d ω| ∂P)/2 := by
  have i := hd.integrable (by norm_num)
  have e (ω : Ω) : d ω * threshold d ω = (|d ω| + d ω)/2 := by
    by_cases h : 0 < d ω
    · rw [threshold,ite_eq_left h,abs_of_pos h]; ring
    rw [threshold,ite_eq_right h,abs_of_nonpos (le_of_not_gt h)]; ring
  unfold moment
  simp_rw [e]
  rw [integral_div,integral_add i.abs i,hd0,add_zero]

theorem zeroL1 {q : Ω → ℝ} (i : MemLp (p-q) 2 P) :
    (∫ ω, |(p-q) ω| ∂P) = 0 ↔ p =ᵐ[P] q := by
  rw [integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => abs_nonneg _)) (i.integrable (by norm_num)).abs]
  simp [EventuallyEq,sub_eq_zero]

end
end CausalEconometrics.RichIV
