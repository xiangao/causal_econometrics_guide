import ProfileInference.DoseWindow

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
namespace CausalEconometrics.Cutoff
noncomputable section

open Set

/-- The three observed entries are score, response and treatment. -/
abbrev Record := ℝ × ℝ × ℝ
abbrev outcome (r : Record) := r.2.1
abbrev uptake (r : Record) := r.2.2
abbrev marginal (L : Measure Record) := L.map Prod.fst
def band (c : ℝ) (S : Set ℝ) (h : ℝ) := Metric.ball c h ∩ S
def Supported (L : Measure Record) (c : ℝ) (S : Set ℝ) :=
  ∀ h : ℝ, 0 < h → marginal L (band c S h) ≠ 0

/-- Conditional mean identity on score events within the given side.
Only the observed law enters the left side. -/
structure Side (L : Measure Record) (c : ℝ) (S : Set ℝ)
    (Y : Record → ℝ) (m : ℝ → ℝ) : Prop where
  measurable : MeasurableSet S
  support : Supported L c S
  integrable : IntegrableOn m S (marginal L)
  continuous : ContinuousAt m c
  conditional : ∀ A : Set ℝ, MeasurableSet A → A ⊆ S →
    (∫ r in Prod.fst ⁻¹' A, Y r ∂L) = ∫ x in A, m x ∂marginal L

def localMean (L : Measure Record) (c : ℝ) (S : Set ℝ) (Y : Record → ℝ) (h : ℝ) :=
  (∫ r in Prod.fst ⁻¹' band c S h, Y r ∂L) / (marginal L).real (band c S h)

def jump (L : Measure Record) (c : ℝ) (Y : Record → ℝ) (h : ℝ) :=
  localMean L c (Ioi c) Y h - localMean L c (Iio c) Y h

variable {L : Measure Record} [IsProbabilityMeasure L] {c : ℝ} {S : Set ℝ}
  {Y : Record → ℝ} {m l r : ℝ → ℝ}

theorem Side.limit (s : Side L c S Y m) :
    Tendsto (localMean L c S Y) (𝓝[>] 0) (𝓝 (m c)) := by
  let : IsProbabilityMeasure (marginal L) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp s.continuous (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hδ)] with h hh hd
  have sub : band c S h ⊆ S := inter_subset_right
  rw [dist_eq_norm,localMean,s.conditional (band c S h) (measurableSet_ball.inter s.measurable) sub]
  refine lt_of_le_of_lt (ContinuousDiD.deviation (s.integrable.mono_set sub)
    (s.support h hh) ?_) (half_lt_self hε)
  intro x hx
  rw [← dist_eq_norm]
  exact (he (lt_trans (Metric.mem_ball.mp hx.1) hd)).le

theorem sideUnique (a : Side L c S Y m) (b : Side L c S Y l) : m c = l c :=
  tendsto_nhds_unique a.limit b.limit

theorem sharp (a : Side L c (Iio c) Y l) (b : Side L c (Ioi c) Y r) :
    Tendsto (jump L c Y) (𝓝[>] 0) (𝓝 (r c - l c)) :=
  b.limit.sub a.limit

def wald (L : Measure Record) (c h : ℝ) := jump L c outcome h / jump L c uptake h

theorem fuzzy {y w p τ : ℝ → ℝ}
    (a : Side L c (Iio c) outcome y)
    (b : Side L c (Ioi c) outcome (fun x => y x + p x*τ x))
    (d : Side L c (Iio c) uptake w)
    (e : Side L c (Ioi c) uptake (fun x => w x + p x))
    (first : p c ≠ 0) :
    Tendsto (wald L c) (𝓝[>] 0) (𝓝 (τ c)) := by
  have h := (sharp a b).div (sharp d e) (by simpa using first)
  unfold wald
  simpa [Pi.div_def,first] using h

omit [IsProbabilityMeasure L] in
theorem noSupport {h : ℝ} (pos : 0 < h)
    (gap : marginal L (Metric.ball c h) = 0) : ¬ Supported L c S :=
  fun f => f h pos (measure_mono_null inter_subset_left gap)

end
end CausalEconometrics.Cutoff
