import ProfileInference.Rank

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section
variable {B : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Joint limit of the reflected estimation error and the B centered
bootstrap errors. The samples at finite n may have ties. -/
def BootstrapLaw (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s : ℕ → ℝ) (θ : ℝ) (fit : ℕ → Ω → ℝ) (draw : ℕ → Ω → Fin B → ℝ) :=
  TendstoInDistribution
    (fun n ω => (s n * (θ - fit n ω),fun k => s n * (draw n ω k - fit n ω)))
    atTop id (fun _ => P) (reference B μ)

variable {s : ℕ → ℝ} {θ : ℝ} {fit : ℕ → Ω → ℝ} {draw : ℕ → Ω → Fin B → ℝ}
    [NullSingletonClass μ]

theorem BootstrapLaw.lowerMiss (law : BootstrapLaw P μ s θ fit draw)
    (pos : ∀ᶠ n in atTop, 0 < s n) (i j : Fin B) (r : ℝ) :
    Tendsto (fun n => P.real {ω | θ < blend i j r (draw n ω)})
      atTop (𝓝 (miss μ i j r)) := by
  let E := {z : ℝ × (Fin B → ℝ) | z.1 < blend i j r z.2}
  have continuous := (continuousBlend i j r).comp (continuous_snd (X := ℝ))
  have me : MeasurableSet E := measurableSet_lt measurable_fst continuous.measurable
  have boundary : ((reference B μ).map id) (frontier E) = 0 := by
    rw [Measure.map_id]
    exact measure_mono_null (frontier_lt_subset_eq continuous_fst continuous)
      (noTie μ _ (continuousBlend i j r).measurable)
  unfold BootstrapLaw at law
  have limit := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    law.tendsto boundary
  change Tendsto _ _ (𝓝 (((reference B μ).map id) E)) at limit
  rw [Measure.map_id] at limit
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ E)).comp limit).congr'
  filter_upwards [pos] with n hn
  change (P.map (fun ω => (s n * (θ - fit n ω),fun k => s n * (draw n ω k - fit n ω))) E).toReal = _
  rw [Measure.map_apply_of_aemeasurable (law.forall_aemeasurable n) me,measureReal_def]
  congr 2
  ext ω
  change s n * (θ - fit n ω) < blend i j r (fun k => s n * (draw n ω k - fit n ω)) ↔ _
  rw [blendAffine _ _ _ _ _ _ hn,mul_lt_mul_iff_right₀ hn,sub_lt_sub_iff_right]
  rfl

theorem upperMiss (law : BootstrapLaw P μ s (-θ) (-fit) (-draw))
    (pos : ∀ᶠ n in atTop, 0 < s n) (i j : Fin B) (r : ℝ) :
    Tendsto (fun n => P.real {ω | blend j.rev i.rev (1-r) (draw n ω) < θ})
      atTop (𝓝 (miss μ i j r)) := by
  simpa only [Pi.neg_apply,blendNeg,neg_lt_neg_iff] using law.lowerMiss pos i j r

def coverage (P : Measure Ω) (L U : ℝ) (lo hi : Ω → ℝ) :=
  P.real {ω | lo ω ≤ L ∧ U ≤ hi ω}

def AtLeast (p : ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ c < p, ∀ᶠ n in atTop, c ≤ v n

theorem coverageBound (P : Measure Ω) [IsProbabilityMeasure P] (L U : ℝ) (lo hi : Ω → ℝ) :
    1 - (P.real {ω | L < lo ω} + P.real {ω | hi ω < U}) ≤ coverage P L U lo hi := by
  let good := {ω | lo ω ≤ L ∧ U ≤ hi ω}
  let left := {ω | L < lo ω}
  let right := {ω | hi ω < U}
  have all : good ∪ (left ∪ right) = Set.univ := by
    ext ω
    simp only [good,left,right,Set.mem_union,Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    grind
  have h := (measureReal_union_le (μ := P) good (left ∪ right)).trans
    (add_le_add le_rfl (measureReal_union_le left right))
  rw [all,probReal_univ] at h
  exact sub_le_iff_le_add.mpr h

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {L U : ℝ} {t : ℕ → ℝ} {lo hi : ℕ → Ω → ℝ} {A C : ℕ → Ω → Fin B → ℝ}

/-- At a fixed number of resamples, the limiting loss of coverage is
at most the sum of the two interpolated reference tail probabilities.
The two endpoint errors may be dependent. -/
theorem intervalLimit (left : BootstrapLaw P μ s L lo A)
    (right : BootstrapLaw P ν t (-U) (-hi) (-C))
    (hs : ∀ᶠ n in atTop, 0 < s n) (ht : ∀ᶠ n in atTop, 0 < t n)
    (i j : Fin B) (r : ℝ) :
    AtLeast (1 - (miss μ i j r + miss ν i j r))
      (fun n => coverage P L U (fun ω => blend i j r (A n ω))
        (fun ω => blend j.rev i.rev (1-r) (C n ω))) := by
  have limit := (left.lowerMiss hs i j r).add (upperMiss right ht i j r)
  intro c hc
  filter_upwards [limit.eventually_lt_const (show miss μ i j r + miss ν i j r < 1-c by linarith)]
    with n hn
  apply le_trans _ (coverageBound P L U _ _)
  exact le_sub_comm.mpr hn.le

theorem rankCoverage (left : BootstrapLaw P μ s L lo A)
    (right : BootstrapLaw P ν t (-U) (-hi) (-C))
    (hs : ∀ᶠ n in atTop, 0 < s n) (ht : ∀ᶠ n in atTop, 0 < t n)
    {i j : Fin B} {r : ℝ} (ij : i ≤ j) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    AtLeast (1 - 2 * ((j.val+1 : ℝ)/(B+1)))
      (fun n => coverage P L U (fun ω => blend i j r (A n ω))
        (fun ω => blend j.rev i.rev (1-r) (C n ω))) := by
  intro c hc
  exact intervalLimit left right hs ht i j r c (by
    linarith [(missBounds μ ij hr).2,(missBounds ν ij hr).2])

/-- When both endpoints coincide and use the same bootstrap draws,
the two misses are disjoint. This makes the bound an equality. -/
theorem pointLimit (left : BootstrapLaw P μ s θ fit draw)
    (right : BootstrapLaw P ν t (-θ) (-fit) (-draw))
    (hs : ∀ᶠ n in atTop, 0 < s n) (ht : ∀ᶠ n in atTop, 0 < t n)
    (meas : ∀ n, Measurable (draw n))
    {i j : Fin B} {r : ℝ} (ij : i ≤ j) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (order : j ≤ j.rev) :
    Tendsto (fun n => coverage P θ θ (fun ω => blend i j r (draw n ω))
      (fun ω => blend j.rev i.rev (1-r) (draw n ω))) atTop
      (𝓝 (1 - (miss μ i j r + miss ν i j r))) := by
  apply (((left.lowerMiss hs i j r).add (upperMiss right ht i j r)).const_sub 1).congr
  intro n
  let u := fun ω => blend i j r (draw n ω)
  let v := fun ω => blend j.rev i.rev (1-r) (draw n ω)
  have mv : Measurable v := (continuousBlend _ _ _).measurable.comp (meas n)
  have mu : Measurable u := (continuousBlend _ _ _).measurable.comp (meas n)
  have valid (ω) : u ω ≤ v ω :=
    (blendBounds ij hr (draw n ω)).2.trans ((orderMono _ order).trans
      (blendBounds (Fin.rev_le_rev.mpr ij) (r := 1-r)
        ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩ (draw n ω)).1)
  have dis : Disjoint {ω | θ < u ω} {ω | v ω < θ} :=
    Set.disjoint_left.mpr fun ω h k => (not_lt.mpr (valid ω)) (lt_trans k h)
  have bad : {ω | u ω ≤ θ ∧ θ ≤ v ω}ᶜ = {ω | θ < u ω} ∪ {ω | v ω < θ} := by
    ext ω
    change ¬ (u ω ≤ θ ∧ θ ≤ v ω) ↔ θ < u ω ∨ v ω < θ
    grind
  have h := measureReal_compl (μ := P) (s := {ω | u ω ≤ θ ∧ θ ≤ v ω})
    ((measurableSet_le mu (measurable_const (a := θ))).inter (measurableSet_le (measurable_const (a := θ)) mv))
  rw [probReal_univ,bad,measureReal_union dis (measurableSet_lt mv measurable_const)] at h
  change 1 - (P.real {ω | θ < u ω} + P.real {ω | v ω < θ}) = P.real {ω | u ω ≤ θ ∧ θ ≤ v ω}
  rw [h,sub_sub_cancel]

end
end CausalEconometrics.Bootstrap
