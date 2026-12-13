import ProfileInference.BinaryIVCompletion
import ProfileInference.BinaryIVProjection

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.BinaryIV
noncomputable section

abbrev Data := Bool × Bool × ℝ

def mean (L : Measure Data) (z : Bool) (f : Bool → ℝ → ℝ) :=
  arm L Prod.fst z (fun o => f o.2.1 o.2.2)
def delta (L : Measure Data) (f : Bool → ℝ → ℝ) := mean L true f - mean L false f
def stage (L : Measure Data) := delta L (fun d _ => bit d)
def interval (L : Measure Data) : Set ℝ :=
  let a := mean L true Trial.bottom - mean L false Trial.top
  Set.Icc a (a + (1 - stage L))

namespace Trial
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (D : Trial Ω)

theorem lawMean (h : D.Randomized P) (z : Bool) (f : Bool → ℝ → ℝ)
    (hf : ∀ d, Measurable (f d)) :
    mean (P.map D.obs) z f = arm P D.Z z (D.value f) := by
  have mo : Measurable D.obs := h.mz.prodMk ((D.muptake h).prodMk
    (measurableSelect (D.muptake h) h.my))
  have mf : Measurable (fun o : Data => f o.2.1 o.2.2) :=
    measurableSelect (U := fun d (o : Data) => f d o.2.2) measurable_snd.fst
      (fun d => (hf d).comp measurable_snd.snd)
  have hs : MeasurableSet {o : Data | o.1 = z} := onArm measurable_fst z
  unfold mean arm Measure.real
  rw [setIntegral_map hs mf.aestronglyMeasurable mo.aemeasurable,Measure.map_apply mo hs]
  rfl

theorem lawStage (h : D.Randomized P) :
    stage (P.map D.obs) = contrast P D.Z D.received := by
  unfold stage delta
  rw [D.lawMean h _ _ (fun _ => measurable_const),
    D.lawMean h _ _ (fun _ => measurable_const)]
  rfl

theorem lawInterval (h : D.Randomized P) :
    interval (P.map D.obs) = Set.Icc (D.lower P) (D.lower P + D.width P) := by
  unfold interval
  rw [D.lawMean h _ _ mBottom,D.lawMean h _ _ mTop,D.lawStage h]
  rfl

variable [IsProbabilityMeasure P]

theorem complierLaw (h : D.Randomized P) (hm : D.MonotoneUptake P)
    (pos : 0 < P.real D.C) (t : Bool) {s : Set ℝ} (hs : MeasurableSet s) :
    0 < stage (P.map D.obs) ∧
    (if t then 1 else -1) *
      delta (P.map D.obs) (fun d y => if d = t then s.indicator (fun _ => (1:ℝ)) y else 0) /
      stage (P.map D.obs) = P.real (D.C ∩ D.Y t ⁻¹' s) / P.real D.C := by
  let f := fun (d : Bool) (y : ℝ) => if d = t then s.indicator (fun _ => (1:ℝ)) y else 0
  have hf : ∀ d, Measurable (f d) := by
    intro d
    by_cases hd : d = t
    · simpa [f,hd] using (measurable_const (a := (1:ℝ))).indicator hs
    simp [f,hd]
  have e : delta (P.map D.obs) f = contrast P D.Z (D.value f) := by
    rw [delta,D.lawMean h _ f hf,D.lawMean h _ f hf,contrast]
  rw [D.lawStage h,D.firstStage h hm,e,D.marginal h hm t hs]
  cases t <;> simp [pos]

theorem sharp (h : D.Randomized P) (b : D.bounded P) (hm : D.MonotoneUptake P) :
    {x | ∃ E : Trial Ω, E.Randomized P ∧ E.bounded P ∧ E.MonotoneUptake P ∧
      P.map E.obs = P.map D.obs ∧ E.ate P = x} = interval (P.map D.obs) := by
  ext x
  constructor
  · rintro ⟨E,he,be,_,eq,rfl⟩
    rw [← eq,E.lawInterval he]
    exact E.ateBounds he be
  · rw [D.lawInterval h]
    intro hx
    obtain ⟨E,he,be,me,eq,r⟩ := D.attain h b hm hx
    exact ⟨E,he,be,me,Measure.map_congr eq,r⟩

end Trial

end
end CausalEconometrics.BinaryIV
