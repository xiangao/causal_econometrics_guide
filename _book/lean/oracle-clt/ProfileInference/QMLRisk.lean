import ProfileInference.PathMean

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.EventQML
noncomputable section

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {m : MeasurableSpace Ω} {L M F : Ω → ℝ}

def mse (P : Measure Ω) (F L : Ω → ℝ) := ∫ ω, (F ω - L ω)^2 ∂P

theorem test (hm : m ≤ mΩ) (h : P[L | m] =ᵐ[P] M)
    (hl : MemLp L 2 P) (ho : MemLp M 2 P) (hf : MemLp F 2 P)
    (hs : StronglyMeasurable[m] F) :
    (∫ ω, (L ω - M ω)*F ω ∂P) = 0 := by
  let : MeasurableSpace Ω := mΩ
  have eq := condExp_mul_of_stronglyMeasurable_right (μ := P) (f := L)
    hs (hl.integrable_mul hf) (hl.integrable (by norm_num))
  simp_rw [sub_mul]
  rw [integral_sub (f := fun ω => L ω * F ω) (g := fun ω => M ω * F ω)
    (hl.integrable_mul hf) (ho.integrable_mul hf),sub_eq_zero]
  change (∫ ω, (L*F) ω ∂P) = _
  rw [← integral_condExp hm]
  apply integral_congr_ae
  filter_upwards [eq,h] with ω he hω
  rw [he,Pi.mul_apply,hω]

/-- The information may contain the whole sample, including the target
unit. No independence between the fit and the target unit is required. -/
theorem squaredError (hm : m ≤ mΩ) (h : P[L | m] =ᵐ[P] M)
    (hl : MemLp L 2 P) (ho : MemLp M 2 P) (hf : MemLp F 2 P)
    (so : StronglyMeasurable[m] M) (sf : StronglyMeasurable[m] F) :
    mse P F L = mse P M L + mse P F M := by
  let : MeasurableSpace Ω := mΩ
  have z := test hm h hl ho (hf.sub ho) (sf.sub so)
  have a : Integrable (fun ω => (M ω - L ω)^2) P := (ho.sub hl).integrable_sq
  have b : Integrable (fun ω => (F ω - M ω)^2) P := (hf.sub ho).integrable_sq
  have c : Integrable (fun ω => (L ω - M ω)*((F-M) ω)) P :=
    (hl.sub ho).integrable_mul (hf.sub ho)
  unfold mse
  rw [← integral_add a b,← sub_zero (∫ ω, (M ω - L ω)^2 + (F ω - M ω)^2 ∂P),
    ← mul_zero (2:ℝ),← z,← integral_const_mul,← integral_sub
      (f := fun ω => (M ω - L ω)^2 + (F ω - M ω)^2) (a.add b) (c.const_mul 2)]
  exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.sub_apply]; ring)

theorem compound {I : Type} [Fintype I] (hm : m ≤ mΩ) (L M F : I → Ω → ℝ)
    (h : ∀ i, P[L i | m] =ᵐ[P] M i)
    (hl : ∀ i, MemLp (L i) 2 P) (ho : ∀ i, MemLp (M i) 2 P)
    (hf : ∀ i, MemLp (F i) 2 P) (so : ∀ i, StronglyMeasurable[m] (M i))
    (sf : ∀ i, StronglyMeasurable[m] (F i)) :
    ∑ i, mse P (F i) (L i) = ∑ i, mse P (M i) (L i) + ∑ i, mse P (F i) (M i) := by
  let : MeasurableSpace Ω := mΩ
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => squaredError hm (h i) (hl i) (ho i) (hf i) (so i) (sf i)

end
end CausalEconometrics.EventQML
