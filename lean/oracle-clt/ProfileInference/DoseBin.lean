import ProfileInference.DoseSample

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ξ : Type} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {L : Measure Record} {X : ℕ → Ξ → Record}
open Finset

def masked (S : Set ℝ) (f : Record → ℝ) := (Prod.fst ⁻¹' S).indicator f
def total (X : ℕ → Ξ → Record) (S : Set ℝ) (f : Record → ℝ) (n : ℕ) (ω : Ξ) :=
  ∑ i ∈ range n, masked S f (X i ω)
def freq (L : Measure Record) (S : Set ℝ) := (mass L).real S

def bin (X : ℕ → Ξ → Record) (S : Set ℝ) (n : ℕ) (ω : Ξ) :=
  total X S diff n ω / total X S (fun _ => 1) n ω

theorem maskedSq (L : Measure Record) {S : Set ℝ} (hs : MeasurableSet S) (f : Record → ℝ) :
    (∫ z, (masked S f z)^2 ∂L) = ∫ z in Prod.fst ⁻¹' S, (f z)^2 ∂L := by
  rw [← integral_indicator (measurable_fst hs)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    by_cases hz : z.1 ∈ S <;> simp [masked,indicator,hz])

theorem freqEq (L : Measure Record) {S : Set ℝ} (hs : MeasurableSet S) :
    freq L S = L.real (Prod.fst ⁻¹' S) := by
  rw [freq,mass,measureReal_def,Measure.map_apply measurable_fst hs]; rfl

omit [IsProbabilityMeasure P] in
theorem Sample.measTotal (s : Sample P L X) {S : Set ℝ} (hs : MeasurableSet S)
    {f : Record → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (total X S f n) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (hf.indicator (measurable_fst hs)).comp (s.meas i)

omit [IsProbabilityMeasure P] in
theorem Sample.measBin (s : Sample P L X) {S : Set ℝ} (hs : MeasurableSet S) (n : ℕ) :
    Measurable (bin X S n) :=
  (s.measTotal hs (by unfold diff; fun_prop) n).div (s.measTotal hs measurable_const n)

theorem Sample.scaled (s : Sample P L X) {S : ℕ → Set ℝ} (hs : ∀ n, MeasurableSet (S n))
    (large : Tendsto (fun n : ℕ => n * freq L (S n)) atTop atTop)
    {f : Record → ℝ} (mf : Measurable f) (lp : MemLp f 2 L) {C c : ℝ}
    (bound : ∀ᶠ n in atTop, (∫ z in Prod.fst ⁻¹' (S n), (f z)^2 ∂L) ≤ C * freq L (S n))
    (lim : Tendsto (fun n => (∫ z in Prod.fst ⁻¹' (S n), f z ∂L) / freq L (S n)) atTop (𝓝 c)) :
    TendstoInMeasure P (fun (n : ℕ) ω => total X (S n) f n ω / (n * freq L (S n)))
      atTop (fun _ => c) := by
  have z := s.noiseLimit (f := fun n => masked (S n) f) (p := fun n => freq L (S n))
    (fun n => mf.indicator (measurable_fst (hs n)))
    (fun n => lp.indicator (measurable_fst (hs n)).nullMeasurableSet) large
    (C := C) (by simpa only [maskedSq L (hs _)] using bound)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    ((s.measTotal (hs n) mf n).div_const _).aestronglyMeasurable)).mpr
  intro k hk
  obtain ⟨j,hj,ae⟩ := (z.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨j,hj,?_⟩
  have top := (hk.comp hj).tendsto_atTop
  filter_upwards [ae] with ω hw
  have h := hw.add (lim.comp top)
  simp only [Pi.zero_apply,zero_add] at h
  apply h.congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with t ht
  let n := k (j t)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ht)
  change noise X L _ _ n ω + (∫ z in Prod.fst ⁻¹' (S n), f z ∂L) / freq L (S n) = _
  unfold noise total masked
  rw [integral_indicator (measurable_fst (hs n)),sub_div,mul_div_mul_left _ _ hn,sub_add_cancel]

end
end CausalEconometrics.ContinuousDiD
