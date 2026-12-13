import ProfileInference.BinaryIVTrial

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

namespace Trial
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (D : Trial Ω)

open scoped Classical in
omit [MeasurableSpace Ω] in
theorem selectEq {V : Ω → Bool} (U : Bool → Ω → ℝ) :
    (fun ω => U (V ω) ω) = {ω | V ω = true}.piecewise (U true) (U false) := by
  funext ω
  cases h : V ω <;> simp [h,Set.piecewise]

theorem integrableSelect {V : Ω → Bool} {U : Bool → Ω → ℝ} (hv : Measurable V)
    (hu : ∀ d, Integrable (U d) P) : Integrable (fun ω => U (V ω) ω) P := by
  rw [selectEq]
  exact Integrable.piecewise (onArm hv true).nullMeasurableSet
    (hu true).integrableOn (hu false).integrableOn

omit [MeasurableSpace Ω] in
theorem switch (f : Bool → ℝ → ℝ) (ω : Ω) :
    D.response f true ω - D.response f false ω =
    D.C.indicator (D.diff f) ω - D.F.indicator (D.diff f) ω := by
  cases h₀ : D.W false ω <;> cases h₁ : D.W true ω <;>
    simp [response,diff,C,F,h₀,h₁,Set.indicator]

theorem signedContrast (h : D.Randomized P) (f : Bool → ℝ → ℝ)
    (hf : ∀ d, Measurable (f d)) (hi : ∀ d, Integrable (fun ω => f d (D.Y d ω)) P) :
    contrast P D.Z (D.value f) =
      (∫ ω in D.C, D.diff f ω ∂P) - ∫ ω in D.F, D.diff f ω ∂P := by
  have ir : ∀ z, Integrable (D.response f z) P := fun z =>
    integrableSelect (U := fun d ω => f d (D.Y d ω)) (h.mw z) hi
  have idf : Integrable (D.diff f) P := (hi true).sub (hi false)
  rw [contrast,D.observedArm h true f hf,D.observedArm h false f hf,
    ← integral_sub (ir true) (ir false)]
  simp_rw [D.switch f]
  rw [integral_sub (idf.indicator (D.mC h)) (idf.indicator (D.mF h)),
    integral_indicator (D.mC h),integral_indicator (D.mF h)]

theorem complierContrast (h : D.Randomized P) (hm : D.MonotoneUptake P)
    (f : Bool → ℝ → ℝ) (hf : ∀ d, Measurable (f d))
    (hi : ∀ d, Integrable (fun ω => f d (D.Y d ω)) P) :
    contrast P D.Z (D.value f) = ∫ ω in D.C, D.diff f ω ∂P := by
  rw [D.signedContrast h f hf hi, ← integral_indicator (D.mF h)]
  have e : D.F.indicator (D.diff f) =ᵐ[P] fun _ => 0 := by
    filter_upwards [hm] with ω hl
    exact Set.indicator_of_notMem (fun a : ω ∈ D.F => Bool.noConfusion
      ((hl a.1).symm.trans a.2)) _
  rw [integral_congr_ae e, integral_zero, sub_zero]

def late (P : Measure Ω) := (∫ ω in D.C, D.gain ω ∂P) / P.real D.C

theorem itt (h : D.Randomized P) (hm : D.MonotoneUptake P)
    (hy : ∀ d, Integrable (D.Y d) P) :
    contrast P D.Z D.outcome = ∫ ω in D.C, D.gain ω ∂P :=
  D.complierContrast h hm (fun _ y => y) (fun _ => measurable_id) hy

variable [IsProbabilityMeasure P]

theorem firstStage (h : D.Randomized P) (hm : D.MonotoneUptake P) :
    contrast P D.Z D.received = P.real D.C := by
  have e := D.complierContrast h hm (fun d _ => bit d)
    (fun _ => measurable_const) (fun _ => integrable_const _)
  change contrast P D.Z D.received = ∫ _ in D.C, (bit true - bit false) ∂P at e
  simpa [bit,setIntegral_const] using e

theorem wald (h : D.Randomized P) (hm : D.MonotoneUptake P)
    (hy : ∀ d, Integrable (D.Y d) P) (pos : 0 < P.real D.C) :
    0 < contrast P D.Z D.received ∧
    contrast P D.Z D.outcome / contrast P D.Z D.received = D.late P := by
  rw [D.itt h hm hy,D.firstStage h hm]
  exact ⟨pos,rfl⟩

theorem marginal (h : D.Randomized P) (hm : D.MonotoneUptake P)
    (t : Bool) {s : Set ℝ} (hs : MeasurableSet s) :
    contrast P D.Z (D.value (fun d y => if d = t then s.indicator (fun _ => (1:ℝ)) y else 0)) =
      (if t then 1 else -1) * P.real (D.C ∩ D.Y t ⁻¹' s) := by
  let f := fun (d : Bool) (y : ℝ) => if d = t then s.indicator (fun _ => (1:ℝ)) y else 0
  have hf : ∀ d, Measurable (f d) := by
    intro d
    by_cases hd : d = t
    · simpa [f,hd] using (measurable_const (a := (1:ℝ))).indicator hs
    simp [f,hd]
  have aux (d : Bool) : (fun ω => s.indicator (fun _ => (1:ℝ)) (D.Y d ω)) =
      (D.Y d ⁻¹' s).indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases ha : D.Y d ω ∈ s <;> simp [ha,Set.indicator,Set.mem_preimage]
  have hi : ∀ d, Integrable (fun ω => f d (D.Y d ω)) P := by
    intro d
    by_cases hd : d = t
    · simpa only [f,hd,↓reduceIte,aux] using
        (integrable_const (μ := P) (1:ℝ)).indicator (hs.preimage (h.my d))
    simp [f,hd]
  rw [D.complierContrast h hm f hf hi]
  cases t <;> simp [diff,f,integral_neg,aux,setIntegral_indicator (hs.preimage (h.my _))]

end Trial

end
end CausalEconometrics.BinaryIV
