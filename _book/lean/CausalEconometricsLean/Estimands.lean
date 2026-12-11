import Mathlib

namespace CausalEconometrics.Estimands
open MeasureTheory

/-- For any probability distribution of X, including a subgroup distribution,
the mean effect in Chapter 2 is determined entirely by that group's mean X. -/
theorem groupMeanEffect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (h : Integrable X μ) :
    (∫ ω, (1 + 2 * X ω) ∂μ) = 1 + 2 * ∫ ω, X ω ∂μ := by
  rw [integral_add (integrable_const _) (h.const_mul _), integral_const_mul]
  simp

/-- In the second design the common uniform draw falls in a compliance
interval whose width decreases once the untreated propensity exceeds 1/2. -/
theorem complierWindow (p : ℝ) :
    min (p + 1/2) 1 - p = min (1/2) (1-p) := by
  rcases le_total (p + 1/2) 1 with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : (1:ℝ)/2 ≤ 1-p)]
    ring
  · rw [min_eq_right h, min_eq_right (by linarith : 1-p ≤ (1:ℝ)/2)]

/-- Reflecting X about 1/2 and the additive noise about zero reflects
the two potential outcomes about 1/4 and 9/4 respectively. -/
theorem reflectedOutcomes (x noise : ℝ) :
    ((1-x)/2-noise) + (x/2+noise) = 2*(1/4 : ℝ) ∧
    (1+5*(1-x)/2-noise) + (1+5*x/2+noise) = 2*(9/4 : ℝ) := by
  constructor <;> ring

/-- Under exclusion, the outcome contrast for a fixed binary response type
is its gain for a complier, minus its gain for a defier, and zero otherwise. -/
theorem offerContrast (d0 d1 : Bool) (y0 y1 : ℝ) :
    (if d1 then y1 else y0) - (if d0 then y1 else y0) =
    (if !d0 && d1 then y1-y0 else 0) - (if d0 && !d1 then y1-y0 else 0) := by
  cases d0 <;> cases d1 <;> simp

/-- Population Wald contrast for any finite distribution of response types.
Integration uses common weights under both interventions (random assignment).
Setting both defier totals to zero yields the complier mean under relevance. -/
theorem waldByResponseType {ι : Type*} [Fintype ι] (w y0 y1 : ι → ℝ)
    (d0 d1 : ι → Bool) :
    (∑ i, w i * ((if d1 i then y1 i else y0 i) - (if d0 i then y1 i else y0 i))) /
      (∑ i, w i * ((if d1 i then 1 else 0) - (if d0 i then 1 else 0))) =
    ((∑ i, w i * (if !d0 i && d1 i then y1 i-y0 i else 0)) -
     (∑ i, w i * (if d0 i && !d1 i then y1 i-y0 i else 0))) /
    ((∑ i, w i * (if !d0 i && d1 i then 1 else 0)) -
     (∑ i, w i * (if d0 i && !d1 i then 1 else 0))) := by
  congr 1 <;> rw [← Finset.sum_sub_distrib] <;> apply Finset.sum_congr rfl <;> intro i _
  · rw [offerContrast, mul_sub]
  · cases h : d0 i <;> cases g : d1 i <;> simp

/-- Both closed half-lines have probability at least one half, the
definition of a population median. Atoms at the center are allowed. -/
def IsMedian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (c : ℝ) :=
  1/2 ≤ μ.real {x | Y x ≤ c} ∧ 1/2 ≤ μ.real {x | c ≤ Y x}

/-- Positive probability between any two candidate medians rules out ties. -/
theorem uniqueMedian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hy : Measurable Y)
    (support : ∀ a b : ℝ, a < b → 0 < μ.real (Y ⁻¹' Set.Ioo a b))
    {c d : ℝ} (hc : IsMedian μ Y c) (hd : IsMedian μ Y d) : c = d := by
  have exclude : ∀ a b : ℝ, IsMedian μ Y a → IsMedian μ Y b → ¬ a < b := by
    intro a b ha hb hab
    let L := Y ⁻¹' Set.Iic a
    let U := Y ⁻¹' Set.Ici b
    let gap := Y ⁻¹' Set.Ioo a b
    have dis : Disjoint L U := Set.disjoint_left.mpr (fun _ hl hu =>
      (not_le.mpr hab) (le_trans hu hl))
    have dg : Disjoint (L ∪ U) gap := by
      apply Set.disjoint_left.mpr
      intro x hx h
      rcases hx with hL | hU
      · exact (not_lt_of_ge hL) h.1
      · exact (not_lt_of_ge hU) h.2
    have bound := measureReal_mono (μ := μ) (Set.subset_univ ((L ∪ U) ∪ gap))
    rw [measureReal_univ_eq_one, measureReal_union dg (hy measurableSet_Ioo),
      measureReal_union dis (hy measurableSet_Ici)] at bound
    have left : 1/2 ≤ μ.real L := ha.1
    have right : 1/2 ≤ μ.real U := hb.2
    have middle : 0 < μ.real gap := support a b hab
    linarith
  exact le_antisymm (le_of_not_gt (exclude d c hd hc)) (le_of_not_gt (exclude c d hc hd))

theorem medianOfReflection {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hy : Measurable Y) (c : ℝ) (r : Ω → Ω)
    (preserves : MeasurePreserving r μ μ) (symmetry : ∀ x, Y (r x) + Y x = 2*c) :
    IsMedian μ Y c := by
  let L := {x | Y x ≤ c}
  let U := {x | c ≤ Y x}
  have hL : MeasurableSet L := measurableSet_le hy measurable_const
  have pre : r ⁻¹' L = U := by
    ext x
    change Y (r x) ≤ c ↔ c ≤ Y x
    constructor <;> intro h <;> linarith [symmetry x]
  have equal := congrArg ENNReal.toReal (preserves.measure_preimage hL.nullMeasurableSet)
  rw [pre] at equal
  change μ.real U = μ.real L at equal
  have cover : L ∪ U = Set.univ := Set.eq_univ_of_forall (fun x => le_total (Y x) c)
  have total := measureReal_union_le (μ := μ) L U
  rw [cover, measureReal_univ_eq_one, equal] at total
  change 1/2 ≤ μ.real L ∧ 1/2 ≤ μ.real U
  rw [equal]
  constructor <;> linarith

/-- Reflection exchanges a weak lower tail at the reflected cutoff with
the complement of the strict lower tail at the original cutoff. Using
a strict inequality keeps the identity valid even with atoms. -/
theorem reflectedOutcomeCDF {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hy : Measurable Y) (c t : ℝ) (r : Ω → Ω)
    (preserves : MeasurePreserving r μ μ) (symmetry : ∀ x, Y (r x) + Y x = 2*c) :
    μ.real {x | Y x ≤ 2*c-t} = 1 - μ.real {x | Y x < t} := by
  have pre : r ⁻¹' {x | Y x ≤ 2*c-t} = {x | Y x < t}ᶜ := by
    ext x
    change Y (r x) ≤ 2*c-t ↔ ¬ Y x < t
    rw [not_lt]
    constructor <;> intro h <;> linarith [symmetry x]
  have h := congrArg ENNReal.toReal (preserves.measure_preimage
    (measurableSet_le hy (measurable_const (a := 2*c-t))).nullMeasurableSet)
  rw [pre] at h
  change μ.real {x | Y x < t}ᶜ = μ.real {x | Y x ≤ 2*c-t} at h
  rw [← h, measureReal_compl (measurableSet_lt hy measurable_const)]
  simp

/-- Independent symmetric X and noise give the chapter's two median centers. -/
theorem exampleMedians (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hx : MeasurePreserving (fun x : ℝ => 1-x) μ μ)
    (hs : MeasurePreserving (fun s : ℝ => -s) ν ν) :
    IsMedian (μ.prod ν) (fun z => z.1/2 + z.2) (1/4) ∧
    IsMedian (μ.prod ν) (fun z => 1+5*z.1/2 + z.2) (9/4) := by
  constructor
  · apply medianOfReflection _ _ (by fun_prop) _ _ (hx.prod hs)
    intro z
    simpa only [Prod.map, sub_eq_add_neg] using (reflectedOutcomes z.1 z.2).1
  · apply medianOfReflection _ _ (by fun_prop) _ _ (hx.prod hs)
    intro z
    simpa only [Prod.map, sub_eq_add_neg] using (reflectedOutcomes z.1 z.2).2

/-- Reversing symmetric treated-outcome noise preserves its distribution
at every x, while changing the gain relative to the original control. -/
theorem reflectedGainCoupling (ν : Measure ℝ)
    (hs : MeasurePreserving (fun s : ℝ => -s) ν ν) (x : ℝ) :
    (∀ B : Set ℝ, MeasurableSet B →
      ν {s | 1+5*x/2-s ∈ B} = ν {s | 1+5*x/2+s ∈ B}) ∧
    (∀ s : ℝ, (1+5*x/2-s) - (x/2+s) = 1+2*x-2*s) := by
  constructor
  · intro B hB
    have h : MeasurableSet ((fun s : ℝ => 1+5*x/2+s) ⁻¹' B) :=
      (by fun_prop : Measurable (fun s : ℝ => 1+5*x/2+s)) hB
    simpa only [Set.preimage, sub_eq_add_neg] using hs.measure_preimage h.nullMeasurableSet
  · intro s
    ring

/-- A subject-specific threshold can use observed baseline covariates.
Whenever treatment harms a subject, either the treated response is below
the threshold or the control response exceeds it. -/
theorem harmThresholdBound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (y₀ y₁ t : Ω → ℝ) :
    μ.real {ω | y₁ ω < y₀ ω} ≤
      μ.real {ω | y₁ ω < t ω} + μ.real {ω | t ω < y₀ ω} := by
  apply (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω h
  change y₁ ω < t ω ∨ t ω < y₀ ω
  change y₁ ω < y₀ ω at h
  by_cases below : y₁ ω < t ω
  · exact Or.inl below
  · exact Or.inr ((le_of_not_gt below).trans_lt h)

/-- Integrating any rank statistic after rotation gives the original
uniform average. Each of the two rank intervals is translated. -/
theorem uniformRankRotation (f : ℝ → ℝ) (d : ℝ)
    (left : IntervalIntegrable f volume 0 d) (right : IntervalIntegrable f volume d 1) :
    (∫ u in (0 : ℝ)..(1-d), f (u+d)) +
      (∫ u in (1-d)..(1 : ℝ), f (u+(d-1))) = ∫ u in (0 : ℝ)..1, f u := by
  rw [intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right]
  rw [zero_add, sub_add_cancel, show 1-d+(d-1) = 0 by ring,
    show 1+(d-1) = d by ring, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals left right

/-- Rotation modulo one preserves the complete uniform rank law. -/
theorem uniformRankRotationLaw (d : ℝ) (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    let R := fun u : ℝ => if u < 1-d then u+d else u+(d-1)
    MeasurePreserving R (volume.restrict (Set.Ico 0 1)) (volume.restrict (Set.Ico 0 1)) := by
  intro R
  have hm : Measurable R := Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add_const _) (measurable_id.add_const _)
  have translate (a b k : ℝ) : (volume.restrict (Set.Ico a b)).map (·+k) =
      volume.restrict (Set.Ico (a+k) (b+k)) := by
    have pres : MeasurePreserving (·+k) (volume : Measure ℝ) volume :=
      ⟨measurable_id.add_const _, map_add_right_eq_self _ _⟩
    simpa using (pres.restrict_preimage (s := Set.Ico (a+k) (b+k)) measurableSet_Ico).map_eq
  have split (c : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1) :
      volume.restrict (Set.Ico (0:ℝ) 1) =
        volume.restrict (Set.Ico 0 c) + volume.restrict (Set.Ico c 1) := by
    rw [← Measure.restrict_union Set.Ico_disjoint_Ico_same measurableSet_Ico,
      Set.Ico_union_Ico_eq_Ico hc.1 hc.2]
  refine ⟨hm, ?_⟩
  rw [split (1-d) ⟨by linarith [hd.2], by linarith [hd.1]⟩, Measure.map_add _ _ hm]
  have left : R =ᵐ[volume.restrict (Set.Ico 0 (1-d))] (·+d) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    exact if_pos hu.2
  have right : R =ᵐ[volume.restrict (Set.Ico (1-d) 1)] (·+(d-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    exact if_neg (not_lt.mpr hu.1)
  rw [Measure.map_congr left, Measure.map_congr right, translate, translate,
    zero_add, sub_add_cancel, show 1-d+(d-1) = 0 by ring, show 1+(d-1) = d by ring,
    add_comm, ← split d hd, ← split (1-d) ⟨by linarith [hd.2], by linarith [hd.1]⟩]

/-- For equal-variance Gaussian arms, the control-minus-treated CDF
has a unique maximum at the midpoint. The derivative is the difference
of the two translated Gaussian densities. -/
theorem gaussianGapMidpoint (gap : ℝ → ℝ) (a b scale c : ℝ)
    (ordered : a < b) (hs : 0 < scale) (hc : 0 < c)
    (density : ∀ t, HasDerivAt gap (c*(Real.exp (-(scale*(t-a)^2)) -
      Real.exp (-(scale*(t-b)^2)))) t) (t : ℝ) (hne : t ≠ (a+b)/2) :
    gap t < gap ((a+b)/2) := by
  have cont : Continuous gap := continuous_iff_continuousAt.mpr
    (fun z => (density z).continuousAt)
  rcases lt_or_gt_of_ne hne with left | right
  · apply (strictMonoOn_of_deriv_pos (convex_Iic ((a+b)/2)) cont.continuousOn ?_)
      left.le Set.right_mem_Iic left
    intro z hz
    rw [interior_Iic] at hz
    change z < (a+b)/2 at hz
    rw [(density z).deriv]
    apply mul_pos hc
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    apply neg_lt_neg
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith [mul_pos (sub_pos.mpr ordered) (show 0 < a+b-2*z by linarith)]
  · apply (strictAntiOn_of_deriv_neg (convex_Ici ((a+b)/2)) cont.continuousOn ?_)
      Set.left_mem_Ici right.le right
    intro z hz
    rw [interior_Ici] at hz
    change (a+b)/2 < z at hz
    rw [(density z).deriv]
    apply mul_neg_of_pos_of_neg hc
    apply sub_neg.mpr
    apply Real.exp_lt_exp.mpr
    apply neg_lt_neg
    apply mul_lt_mul_of_pos_left _ hs
    nlinarith [mul_pos (sub_pos.mpr ordered) (show 0 < 2*z-a-b by linarith)]

/-- Rotate the control rank upward by d, wrapping at one. On the
nonwrapping segment the control outcome exceeds the treated outcome if
the arm CDF gap at the treated outcome is strictly smaller than d. -/
theorem rotatedRankHarm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (u : Ω → ℝ) (Q₀ Q₁ F₀ : ℝ → ℝ) (d : ℝ)
    (cdf : μ.real {ω | u ω < 1-d} = 1-d)
    (gap : ∀ᵐ ω ∂μ, u ω < 1-d → F₀ (Q₁ (u ω)) < u ω + d)
    (inverse : ∀ᵐ ω ∂μ, u ω < 1-d → (Q₁ (u ω) < Q₀ (u ω+d) ↔
      F₀ (Q₁ (u ω)) < u ω+d)) :
    1-d ≤ μ.real {ω | Q₁ (u ω) <
      Q₀ (if u ω < 1-d then u ω+d else u ω+d-1)} := by
  apply le_trans (le_of_eq cdf.symm)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [gap, inverse] with ω hg hi
  intro h
  change u ω < 1-d at h
  change Q₁ (u ω) < Q₀ (if u ω < 1-d then u ω+d else u ω+d-1)
  rw [if_pos h]
  exact (hi h).2 (hg h)

/-- Exact harm rate at a fixed covariate profile. The control CDF
dominates the treated CDF. Their gap has a unique maximum at m, an
outcome hit with probability zero. Rotation by that maximum harms
precisely the nonwrapping ranks up to a null event. -/
theorem rotatedRankHarmExact {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u treated : Ω → ℝ) (F₀ F₁ Q₀ : ℝ → ℝ) (m d : ℝ)
    (unit : d ≤ 1) (mass : μ.real {ω | u ω < 1-d} = 1-d)
    (rank : ∀ᵐ ω ∂μ, F₁ (treated ω) = u ω)
    (noTie : ∀ᵐ ω ∂μ, treated ω ≠ m)
    (dominance : ∀ t, F₁ t ≤ F₀ t)
    (strictGap : ∀ t, t ≠ m → F₀ t - F₁ t < d)
    (inverse : ∀ᵐ ω ∂μ, ∀ v ∈ Set.Ioo (0 : ℝ) 1, treated ω < Q₀ v ↔ F₀ (treated ω) < v)
    (interiorRank : ∀ᵐ ω ∂μ, (if u ω < 1-d then u ω+d else u ω+d-1) ∈ Set.Ioo (0 : ℝ) 1) :
    μ.real {ω | treated ω < Q₀ (if u ω < 1-d then u ω+d else u ω+d-1)} = 1-d := by
  refine Eq.trans ?_ mass
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [rank, noTie, inverse, interiorRank] with ω hr hm hi hv
  apply propext
  change (treated ω < Q₀ _ ↔ u ω < 1-d)
  rw [hi _ hv]
  by_cases h : u ω < 1-d
  · rw [if_pos h]
    exact iff_of_true (by linarith [strictGap _ hm]) h
  · rw [if_neg h]
    exact iff_of_false (by linarith [dominance (treated ω)]) h

/-- Joint measurability for the Chapter 2 Gaussian pairing. F and Q are
the measurable standard-noise CDF and quantile, with arbitrary measurable
endpoint conventions. The two conditional means and the midpoint gap
vary with the covariate, which determines the rank wrap threshold. -/
theorem measurableGaussianPairHarm (F Q : ℝ → ℝ) (hF : Measurable F)
    (hQ : Measurable Q) (σ : ℝ) :
    let d := fun x : ℝ => 1 - 2*F (-(1+2*x)/(2*σ))
    let v := fun z : ℝ × ℝ => if z.2 < 1-d z.1 then z.2+d z.1 else z.2+d z.1-1
    MeasurableSet {z : ℝ × ℝ | 1+5*z.1/2+σ*Q z.2 < z.1/2+σ*Q (v z)} := by
  intro d v
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hv : Measurable v := by
    apply Measurable.ite (measurableSet_lt measurable_snd (measurable_const.sub
      (hd.comp measurable_fst)))
    · exact measurable_snd.add (hd.comp measurable_fst)
    · exact (measurable_snd.add (hd.comp measurable_fst)).sub measurable_const
  apply measurableSet_lt <;> fun_prop

/-- Aggregate an attained conditional harm rate over a population with
independent covariate and rank draws. A measurable joint harm event and
almost-everywhere conditional equality suffice. -/
theorem populationHarmFromProfiles {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (μ : Measure X) (ν : Measure U) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (harm : Set (X × U)) (meas : MeasurableSet harm) (gap : X → ℝ)
    (profile : ∀ᵐ x ∂μ, ν.real {u | (x,u) ∈ harm} = 1-gap x) :
    (μ.prod ν).real harm = ∫ x, 1-gap x ∂μ := by
  rw [← integral_indicator_one meas]
  refine (integral_prod (μ := μ) (ν := ν) (harm.indicator 1) ((integrable_const (1 : ℝ)).indicator meas)).trans ?_
  apply integral_congr_ae
  filter_upwards [profile] with x hx
  let slice := (fun u : U => (x,u)) ⁻¹' harm
  have hm : MeasurableSet slice := (measurable_const.prodMk measurable_id) meas
  change (∫ u, slice.indicator 1 u ∂ν) = _
  rw [integral_indicator_one hm]
  exact hx

open ProbabilityTheory Set

/-- Differentiate the actual Gaussian measure's CDF by writing it as
its value at zero plus the interval integral of its density. -/
theorem gaussianCDFDerivative (m : ℝ) (v : NNReal) (hv : v ≠ 0) (t : ℝ) :
    HasDerivAt (fun z => cdf (gaussianReal m v) z) (gaussianPDFReal m v t) t := by
  let f := gaussianPDFReal m v
  have hi : Integrable f := integrable_gaussianPDFReal m v
  have hc : Continuous f := by unfold f; rw [gaussianPDFReal_def]; fun_prop
  have eq : ∀ z : ℝ, cdf (gaussianReal m v) z = ∫ x in Iic z, f x := by
    intro z
    rw [cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral m hv,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v))]
  have deriv := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := t) hi.intervalIntegrable
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have repr : (fun z => cdf (gaussianReal m v) z) =
      (fun z => (∫ x in (0 : ℝ)..z, f x) + ∫ x in Iic 0, f x) := by
    funext z
    rw [eq, ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  rw [repr]
  exact deriv.add_const _

/-- Every interior Gaussian rank has a unique quantile. At that quantile,
comparing outcomes is equivalent to comparing their CDF ranks. -/
theorem gaussianQuantileOrder (m : ℝ) (v : NNReal) (hv : v ≠ 0)
    (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃! q : ℝ, cdf (gaussianReal m v) q = p ∧
      ∀ y : ℝ, y < q ↔ cdf (gaussianReal m v) y < p := by
  let F : ℝ → ℝ := cdf (gaussianReal m v)
  have cont : Continuous F := continuous_iff_continuousAt.mpr
    (fun x => (gaussianCDFDerivative m v hv x).continuousAt)
  have mono : StrictMono F := strictMono_of_deriv_pos (fun x => by
    rw [(gaussianCDFDerivative m v hv x).deriv]
    exact gaussianPDFReal_pos m v x hv)
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal m v)).eventually_lt_const hp.1).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal m v)).eventually_const_lt hp.2).exists
  obtain ⟨q, hq⟩ := intermediate_value_univ a b cont ⟨ha.le, hb.le⟩
  refine ⟨q, ⟨hq, fun y => ?_⟩, fun y hy => mono.injective (hy.1.trans hq.symm)⟩
  change y < q ↔ F y < p
  rw [← hq, mono.lt_iff_lt]

/-- Choose one measurable Gaussian quantile function on all real ranks.
Only its values on the open unit interval enter the rank construction. -/
theorem gaussianQuantileMeasurable (m : ℝ) (v : NNReal) (hv : v ≠ 0) :
    ∃ Q : ℝ → ℝ, Measurable Q ∧ ∀ p ∈ Ioo (0 : ℝ) 1,
      cdf (gaussianReal m v) (Q p) = p ∧
      ∀ y : ℝ, y < Q p ↔ cdf (gaussianReal m v) y < p := by
  classical
  choose q spec using fun u : Ioo (0 : ℝ) 1 =>
    (gaussianQuantileOrder m v hv u u.property).exists
  have hq : Measurable q := by
    apply measurable_of_Ioi
    intro y
    have eq : q ⁻¹' Ioi y =
        {u : Ioo (0 : ℝ) 1 | cdf (gaussianReal m v) y < (u : ℝ)} :=
      Set.ext fun u => (spec u).2 y
    rw [eq]
    exact measurableSet_lt measurable_const measurable_subtype_coe
  obtain ⟨Q, hm, agrees⟩ := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).exists_measurable_extend
    hq (fun _ => ⟨(0 : ℝ)⟩)
  refine ⟨Q, hm, fun p hp => ?_⟩
  have same : Q p = q ⟨p,hp⟩ := congrFun agrees ⟨p,hp⟩
  rw [same]
  exact spec ⟨p,hp⟩

/-- The constructed Gaussian quantile pushes a uniform rank to the
Gaussian measure. The source may be any probability space carrying that
rank, so the same statement applies after a measure-preserving rotation. -/
theorem gaussianQuantileLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (u : Ω → ℝ) (hu : Measurable u)
    (interior : ∀ᵐ ω ∂μ, u ω ∈ Ioo (0 : ℝ) 1)
    (uniform : ∀ t ∈ Icc (0 : ℝ) 1, μ.real {ω | u ω ≤ t} = t)
    (m : ℝ) (v : NNReal) (hv : v ≠ 0) :
    ∃ Q : ℝ → ℝ, Measurable Q ∧ μ.map (Q ∘ u) = gaussianReal m v ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, cdf (gaussianReal m v) (Q p) = p ∧
        ∀ y : ℝ, y < Q p ↔ cdf (gaussianReal m v) y < p := by
  obtain ⟨Q,hQ,inv⟩ := gaussianQuantileMeasurable m v hv
  refine ⟨Q,hQ,?_,inv⟩
  have hm := hQ.comp hu
  letI := isProbabilityMeasure_map hm.aemeasurable (μ := μ)
  apply Measure.eq_of_cdf
  ext y
  rw [cdf_eq_real, Measure.real, Measure.map_apply hm measurableSet_Iic]
  have equal : μ ((Q ∘ u) ⁻¹' Iic y) = μ {ω | u ω ≤ cdf (gaussianReal m v) y} := by
    apply measure_congr
    filter_upwards [interior] with ω hω
    apply propext
    change Q (u ω) ≤ y ↔ u ω ≤ cdf (gaussianReal m v) y
    simpa only [not_lt] using not_congr ((inv _ hω).2 y)
  rw [equal]
  exact uniform _ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

/-- A single quantile function produces the same Gaussian arm law for
every rotation of a Lebesgue-uniform rank on the unit interval. -/
theorem rotatedGaussianArmLaw (m : ℝ) (v : NNReal) (hv : v ≠ 0) :
    let μ := volume.restrict (Ico (0 : ℝ) 1)
    ∃ Q : ℝ → ℝ, Measurable Q ∧ (∀ d ∈ Icc (0 : ℝ) 1,
      μ.map (fun u => Q (if u < 1-d then u+d else u+(d-1))) = gaussianReal m v) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, cdf (gaussianReal m v) (Q p) = p ∧
        ∀ y : ℝ, y < Q p ↔ cdf (gaussianReal m v) y < p := by
  intro μ
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  have inside : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), u ∈ Ioo 0 1
    rw [← restrict_Ioo_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  have uniform : ∀ t ∈ Icc (0 : ℝ) 1, μ.real {u | u ≤ t} = t := by
    intro t ht
    have inter : {u : ℝ | u ≤ t} ∩ Icc 0 1 = Icc 0 t := by
      ext u
      change (u ≤ t ∧ 0 ≤ u ∧ u ≤ 1) ↔ 0 ≤ u ∧ u ≤ t
      constructor
      · rintro ⟨h,a,b⟩; exact ⟨a,h⟩
      · rintro ⟨a,b⟩; exact ⟨b,a,b.trans ht.2⟩
    simp [μ, Measure.real, restrict_Ico_eq_restrict_Icc,
      Measure.restrict_apply measurableSet_Iic, inter, Real.volume_Icc, ht.1]
  obtain ⟨Q,hQ,law,inv⟩ := gaussianQuantileLaw μ id measurable_id inside uniform m v hv
  refine ⟨Q,hQ,?_,inv⟩
  intro d hd
  have rot := uniformRankRotationLaw d hd
  exact ((MeasurePreserving.mk hQ (by simpa using law)).comp rot).map_eq

/-- Translating the Gaussian mean is equivalent to subtracting the
translation from the CDF cutoff. This includes zero variance. -/
theorem gaussianCDFLocation (m shift t : ℝ) (v : NNReal) :
    cdf (gaussianReal (m+shift) v) t = cdf (gaussianReal m v) (t-shift) := by
  rw [cdf_eq_real, cdf_eq_real, ← gaussianReal_map_add_const, Measure.real,
    Measure.map_apply (by fun_prop : Measurable (fun x : ℝ => x+shift)) measurableSet_Iic]
  have pre : (fun x : ℝ => x+shift) ⁻¹' Iic t = Iic (t-shift) := by
    ext x
    change x+shift ≤ t ↔ x ≤ t-shift
    constructor <;> intro h <;> linarith
  rw [pre]
  rfl

/-- The complement of the maximum Gaussian CDF gap equals twice the
lower tail of the centered noise at minus half the arm-mean difference. -/
theorem gaussianMidpointHarmTail (a b : ℝ) (v : NNReal) (hv : v ≠ 0) :
    1 - (cdf (gaussianReal a v) ((a+b)/2) - cdf (gaussianReal b v) ((a+b)/2)) =
      2 * cdf (gaussianReal 0 v) ((a-b)/2) := by
  let μ := gaussianReal 0 v
  let t := (a-b)/2
  have neg : MeasurePreserving (fun x : ℝ => -x) μ μ := by
    refine ⟨measurable_neg, ?_⟩
    simpa [μ] using (gaussianReal_map_const_mul (μ := 0) (v := v) (-1))
  have refl := reflectedOutcomeCDF μ id measurable_id 0 t _ neg (by intro; simp)
  have atom : μ {t} = 0 := by
    rw [show μ = gaussianReal 0 v by rfl, gaussianReal_apply 0 hv]
    simp
  have tails := measureReal_congr (Iio_ae_eq_Iic' atom)
  change μ.real (Iic (2*0-t)) = 1 - μ.real (Iio t) at refl
  rw [tails] at refl
  have loc (m : ℝ) := gaussianCDFLocation 0 m ((a+b)/2) v
  simp only [zero_add] at loc
  rw [loc a, loc b, show (a+b)/2-a = 2*0-t by dsimp [t]; ring,
    show (a+b)/2-b = t by dsimp [t]; ring]
  simp only [cdf_eq_real]
  change 1-(μ.real (Iic (2*0-t))-μ.real (Iic t)) = 2*μ.real (Iic t)
  linarith

/-- Every coupling with the stated Gaussian marginals obeys the midpoint
bound, even if its two outcomes are perfectly dependent. -/
theorem gaussianHarmUpper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (y₀ y₁ : Ω → ℝ) (a b : ℝ) (v : NNReal) (hv : v ≠ 0)
    (control : MeasurePreserving y₀ μ (gaussianReal a v))
    (treated : MeasurePreserving y₁ μ (gaussianReal b v)) :
    μ.real {ω | y₁ ω < y₀ ω} ≤ 2 * cdf (gaussianReal 0 v) ((a-b)/2) := by
  let t := (a+b)/2
  have prob (y : Ω → ℝ) (m : ℝ) (law : MeasurePreserving y μ (gaussianReal m v)) :
      μ.real {ω | y ω ≤ t} = cdf (gaussianReal m v) t := by
    rw [cdf_eq_real, ← law.map_eq]
    simp only [Measure.real, Measure.map_apply law.measurable measurableSet_Iic]
    rfl
  have upper : μ.real {ω | t < y₀ ω} = 1 - cdf (gaussianReal a v) t := by
    rw [← prob y₀ a control, ← measureReal_univ_eq_one (μ := μ),
      ← measureReal_compl (measurableSet_le control.measurable measurable_const)]
    congr 1
    ext ω
    simp
  have incl : {ω | y₁ ω < t} ⊆ {ω | y₁ ω ≤ t} := by
    intro ω h
    exact (show y₁ ω < t from h).le
  calc
    _ ≤ μ.real {ω | y₁ ω < t} + μ.real {ω | t < y₀ ω} := harmThresholdBound μ y₀ y₁ (fun _ => t)
    _ ≤ μ.real {ω | y₁ ω ≤ t} + μ.real {ω | t < y₀ ω} :=
      add_le_add_right (measureReal_mono incl) _
    _ = _ := by rw [prob y₁ b treated, upper, ← gaussianMidpointHarmTail a b v hv]; dsimp [t]; ring

/-- Strict stochastic ordering of the two arms at every finite cutoff. -/
theorem gaussianArmCDFOrder (a b t : ℝ) (v : NNReal) (hv : v ≠ 0) (hab : a < b) :
    cdf (gaussianReal b v) t < cdf (gaussianReal a v) t := by
  have mono : StrictMono (fun z => cdf (gaussianReal a v) z) :=
    strictMono_of_deriv_pos (fun z => by
      rw [(gaussianCDFDerivative a v hv z).deriv]
      exact gaussianPDFReal_pos a v z hv)
  have shift := gaussianCDFLocation a (b-a) t v
  rw [show a+(b-a)=b by ring] at shift
  rw [shift]
  exact mono (by linarith)

/-- The midpoint result instantiated with the two Gaussian measures. -/
theorem gaussianCDFGapStrict (a b : ℝ) (v : NNReal) (hv : v ≠ 0)
    (hab : a < b) (t : ℝ) (hne : t ≠ (a+b)/2) :
    cdf (gaussianReal a v) t - cdf (gaussianReal b v) t <
      cdf (gaussianReal a v) ((a+b)/2) - cdf (gaussianReal b v) ((a+b)/2) := by
  have pos : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  apply gaussianGapMidpoint _ a b (1/(2*v)) (Real.sqrt (2*Real.pi*v))⁻¹
    hab (by positivity) (by positivity) _ t hne
  intro z
  have h := (gaussianCDFDerivative a v hv z).sub (gaussianCDFDerivative b v hv z)
  convert h using 1 <;> simp only [gaussianPDFReal, mul_sub, div_eq_mul_inv,
    one_mul, neg_mul, mul_comm ((2*(v:ℝ))⁻¹)]

/-- At any fixed profile with ordered Gaussian arm means and a common
positive variance, a pair with the prescribed arm laws attains the
midpoint upper bound for strict harm. -/
theorem commonGaussianHarmPair (v : NNReal) (hv : v ≠ 0) :
    let μ := volume.restrict (Ico (0 : ℝ) 1)
    ∃ Q : ℝ → ℝ, Measurable Q ∧ ∀ a b : ℝ, a < b →
      let d := 1-2*cdf (gaussianReal 0 v) ((a-b)/2)
      let Y₀ := fun u : ℝ => Q (if u < 1-d then u+d else u+d-1) + a
      let Y₁ := fun u : ℝ => Q u + b
      μ.map Y₀ = gaussianReal a v ∧ μ.map Y₁ = gaussianReal b v ∧
        μ.real {u | Y₁ u < Y₀ u} = 2*cdf (gaussianReal 0 v) ((a-b)/2) := by
  intro μ
  obtain ⟨Q,hQ,law,inv⟩ := rotatedGaussianArmLaw 0 v hv
  refine ⟨Q,hQ,?_⟩
  intro a b hab
  let m := (a+b)/2
  let F₀ := cdf (gaussianReal a v)
  let F₁ := cdf (gaussianReal b v)
  let d := F₀ m - F₁ m
  have hd : d ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (gaussianArmCDFOrder a b m v hv hab).le,
    (sub_le_self _ (cdf_nonneg _ _)).trans (cdf_le_one _ _)⟩
  let R := fun u : ℝ => if u < 1-d then u+d else u+d-1
  have rot : MeasurePreserving R μ μ := by
    simpa only [R, add_sub_assoc] using uniformRankRotationLaw d hd
  have inside : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) 1 := by
    change ∀ᵐ u ∂volume.restrict (Ico (0 : ℝ) 1), u ∈ Ioo 0 1
    rw [← restrict_Ioo_eq_restrict_Ico]
    exact ae_restrict_mem measurableSet_Ioo
  have shift (c z : ℝ) : cdf (gaussianReal c v) z = cdf (gaussianReal 0 v) (z-c) := by
    simpa using gaussianCDFLocation 0 c z v
  have i₁ (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) : F₁ (Q u+b) = u := by
    change cdf (gaussianReal b v) _ = _
    simpa [shift b] using (inv u hu).1
  have mapped (c k : ℝ) (hk : k ∈ Icc (0:ℝ) 1) :
      μ.map (fun u => Q (if u < 1-k then u+k else u+k-1)+c) = gaussianReal c v := by
    have h := law k hk
    have hm : Measurable (fun u : ℝ => Q (if u < 1-k then u+k else u+(k-1))) :=
      hQ.comp (uniformRankRotationLaw k hk).measurable
    have eq := Measure.map_map (by fun_prop : Measurable (fun z : ℝ => z+c)) hm (μ := μ)
    rw [h, gaussianReal_map_add_const, zero_add] at eq
    simpa [Function.comp_def, add_sub_assoc] using eq.symm
  dsimp only
  have deq : 1-2*cdf (gaussianReal 0 v) ((a-b)/2) = d := by
    have h := gaussianMidpointHarmTail a b v hv
    dsimp [d,F₀,F₁,m]
    linarith
  rw [deq]
  refine ⟨mapped a d hd,?_,?_⟩
  · refine (Measure.map_congr ?_).trans (mapped b 0 (by constructor <;> norm_num))
    filter_upwards [inside] with u hu
    simp [hu.2]
  · refine Eq.trans ?_ (gaussianMidpointHarmTail a b v hv)
    apply rotatedRankHarmExact μ id (fun u => Q u+b) F₀ F₁ (fun u => Q u+a) m d hd.2
    · change (μ (Iio (1-d))).toReal = 1-d
      have inter : Iio (1-d) ∩ Ico 0 1 = Ico 0 (1-d) := by
        ext x
        change (x < 1-d ∧ 0 ≤ x ∧ x < 1) ↔ 0 ≤ x ∧ x < 1-d
        constructor
        · rintro ⟨h,j,_⟩; exact ⟨j,h⟩
        · rintro ⟨j,h⟩; exact ⟨h,j,by linarith [hd.1]⟩
      simp [μ, Measure.restrict_apply measurableSet_Iio, inter, Real.volume_Ico,
        sub_nonneg.mpr hd.2]
    · filter_upwards [inside] with u hu using i₁ u hu
    · have miss : ∀ᵐ u ∂μ, u ≠ F₁ m := by
        apply ae_restrict_of_ae
        rw [ae_iff]
        simp
      filter_upwards [inside, miss] with u hu hn
      intro he
      exact hn ((i₁ u hu).symm.trans (congrArg (fun x => F₁ x) he))
    · exact fun t => (gaussianArmCDFOrder a b t v hv hab).le
    · exact fun t ht => gaussianCDFGapStrict a b v hv hab t ht
    · apply ae_of_all
      intro u p hp
      change Q u+b < Q p+a ↔ cdf (gaussianReal a v) (Q u+b) < p
      rw [shift, ← (inv p hp).2]
      constructor <;> intro h <;> linarith
    · exact rot.quasiMeasurePreserving.ae inside

theorem gaussianHarmPair (a b : ℝ) (v : NNReal) (hv : v ≠ 0) (hab : a < b) :
    let μ := volume.restrict (Ico (0 : ℝ) 1)
    ∃ Y₀ Y₁ : ℝ → ℝ, μ.map Y₀ = gaussianReal a v ∧ μ.map Y₁ = gaussianReal b v ∧
      μ.real {u | Y₁ u < Y₀ u} = 2*cdf (gaussianReal 0 v) ((a-b)/2) := by
  intro μ
  obtain ⟨Q,_,all⟩ := commonGaussianHarmPair v hv
  exact ⟨_,_,all a b hab⟩

/-- Chapter 2's single joint pairing for a uniform covariate and rank.
Each conditional arm law is preserved, and integrating the exact
conditional harm rate gives the population upper-bound integral. -/
theorem chapterTwoPopulationHarm (v : NNReal) (hv : v ≠ 0) :
    let μ := volume.restrict (Ico (0 : ℝ) 1)
    ∃ Y₀ Y₁ : ℝ × ℝ → ℝ, Measurable Y₀ ∧ Measurable Y₁ ∧
      (∀ x ∈ Ico (0 : ℝ) 1, μ.map (fun u => Y₀ (x,u)) = gaussianReal (x/2) v ∧
        μ.map (fun u => Y₁ (x,u)) = gaussianReal (1+5*x/2) v) ∧
      (μ.prod μ).real {z | Y₁ z < Y₀ z} =
        ∫ x, 2*cdf (gaussianReal 0 v) (-(1+2*x)/2) ∂μ := by
  intro μ
  letI : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Ico]⟩
  obtain ⟨Q,hQ,all⟩ := commonGaussianHarmPair v hv
  let tail := fun x : ℝ => 2*cdf (gaussianReal 0 v) (-(1+2*x)/2)
  let d := fun x => 1-tail x
  let R := fun z : ℝ × ℝ => if z.2 < 1-d z.1 then z.2+d z.1 else z.2+d z.1-1
  have hF : Measurable (fun z => cdf (gaussianReal 0 v) z) :=
    (continuous_iff_continuousAt.mpr (fun z => (gaussianCDFDerivative 0 v hv z).continuousAt)).measurable
  have hd : Measurable d := by dsimp [d,tail]; fun_prop
  have hR : Measurable R := Measurable.ite
    (measurableSet_lt measurable_snd (measurable_const.sub (hd.comp measurable_fst)))
    (measurable_snd.add (hd.comp measurable_fst))
    ((measurable_snd.add (hd.comp measurable_fst)).sub measurable_const)
  let Y₀ := fun z : ℝ × ℝ => Q (R z)+z.1/2
  let Y₁ := fun z : ℝ × ℝ => Q z.2+(1+5*z.1/2)
  have h₀ : Measurable Y₀ := by dsimp [Y₀]; fun_prop
  have h₁ : Measurable Y₁ := by dsimp [Y₁]; fun_prop
  have each (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) := all (x/2) (1+5*x/2) (by linarith [hx.1])
  simp only [show ∀ x : ℝ, (x/2-(1+5*x/2))/2 = -(1+2*x)/2 by intro; ring] at each
  refine ⟨Y₀,Y₁,h₀,h₁,fun x hx => ⟨(each x hx).1,(each x hx).2.1⟩,?_⟩
  have agg := populationHarmFromProfiles μ μ {z | Y₁ z < Y₀ z}
    (measurableSet_lt h₁ h₀) d (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
      simpa only [Y₀,Y₁,R,d,tail,sub_sub_cancel,Set.mem_setOf_eq] using (each x hx).2.2)
  simpa only [d, sub_sub_cancel] using agg

/-- Population upper bound for any measurable pairing with Chapter 2's
conditional Gaussian laws. The profile distribution can be arbitrary. -/
theorem chapterTwoPopulationHarmUpper {U : Type*} [MeasurableSpace U]
    (μ : Measure ℝ) (ν : Measure U) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (Y₀ Y₁ : ℝ × U → ℝ) (h₀ : Measurable Y₀) (h₁ : Measurable Y₁)
    (v : NNReal) (hv : v ≠ 0)
    (laws : ∀ᵐ x ∂μ, ν.map (fun u => Y₀ (x,u)) = gaussianReal (x/2) v ∧
      ν.map (fun u => Y₁ (x,u)) = gaussianReal (1+5*x/2) v) :
    (μ.prod ν).real {z | Y₁ z < Y₀ z} ≤
      ∫ x, 2*cdf (gaussianReal 0 v) (-(1+2*x)/2) ∂μ := by
  let harm := {z | Y₁ z < Y₀ z}
  have hm : MeasurableSet harm := measurableSet_lt h₁ h₀
  let rate := fun x => ν.real (Prod.mk x ⁻¹' harm)
  have agg := populationHarmFromProfiles μ ν harm hm (fun x => 1-rate x)
    (by filter_upwards with x; simp only [sub_sub_cancel]; rfl)
  simp only [sub_sub_cancel] at agg
  rw [agg]
  have hF := (continuous_iff_continuousAt.mpr
    (fun z => (gaussianCDFDerivative 0 v hv z).continuousAt)).measurable
  apply integral_mono_ae (Measure.integrable_measure_prodMk_left hm (measure_ne_top _ _))
  · apply (integrable_const (2 : ℝ)).mono'
    · apply Measurable.aestronglyMeasurable
      exact measurable_const.mul (hF.comp (by fun_prop))
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (cdf_nonneg _ _))]
      linarith [cdf_le_one (gaussianReal 0 v) (-(1+2*x)/2)]
  · filter_upwards [laws] with x hx
    have pair : Measurable (Prod.mk x : U → ℝ × U) := measurable_const.prodMk measurable_id
    have bound := gaussianHarmUpper ν (fun u => Y₀ (x,u)) (fun u => Y₁ (x,u)) (x/2) (1+5*x/2) v hv ⟨h₀.comp pair,hx.1⟩ ⟨h₁.comp pair,hx.2⟩
    simpa only [show (x/2-(1+5*x/2))/2 = -(1+2*x)/2 by ring] using bound

/-- Integrating the centered Gaussian CDF reduces to two endpoint values. -/
theorem gaussianCDFInterval (v : NNReal) (hv : v ≠ 0) (a b : ℝ) :
    (∫ t in a..b, cdf (gaussianReal 0 v) t) =
      (b * cdf (gaussianReal 0 v) b + v * gaussianPDFReal 0 v b) -
      (a * cdf (gaussianReal 0 v) a + v * gaussianPDFReal 0 v a) := by
  have nz : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have density (t : ℝ) : HasDerivAt (gaussianPDFReal 0 v)
      (-(t / v) * gaussianPDFReal 0 v t) t := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    convert ((((hasDerivAt_id t).pow 2).neg.div_const (2 * (v : ℝ))).exp.const_mul
      (Real.sqrt (2 * Real.pi * v))⁻¹) using 1 <;> simp [id] <;> field_simp <;> ring
  have derivative (t : ℝ) : HasDerivAt
      (fun x => x * cdf (gaussianReal 0 v) x + v * gaussianPDFReal 0 v x)
      (cdf (gaussianReal 0 v) t) t := by
    convert ((hasDerivAt_id t).mul (gaussianCDFDerivative 0 v hv t)).add
      ((density t).const_mul (v : ℝ)) using 1 <;> simp [id] <;> field_simp <;> ring
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t)
    ((continuous_iff_continuousAt.mpr (fun t => (gaussianCDFDerivative 0 v hv t).continuousAt)).intervalIntegrable a b)

/-- Adding an independent nondegenerate Gaussian gives positive probability
to every open interval, for any measurable baseline signal. -/
theorem gaussianOutcomeSupport {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f)
    (v : NNReal) (hv : v ≠ 0) (a b : ℝ) (hab : a < b) :
    0 < (μ.prod (gaussianReal 0 v)).real
      ((fun z : Ω × ℝ => f z.1 + z.2) ⁻¹' Ioo a b) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro null
  have hs := (hf.comp measurable_fst).add measurable_snd
  have ae := (Measure.measure_prod_null (hs measurableSet_Ioo)).mp null
  obtain ⟨x, hx⟩ := ae.exists
  have eq : Prod.mk x ⁻¹' ((fun z : Ω × ℝ => f z.1 + z.2) ⁻¹' Ioo a b) =
      Ioo (a - f x) (b - f x) := by
    ext u
    change (a < f x + u ∧ f x + u < b) ↔ (a - f x < u ∧ u < b - f x)
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  change (gaussianReal 0 v) (Prod.mk x ⁻¹' ((fun z : Ω × ℝ => f z.1 + z.2) ⁻¹' Ioo a b)) = 0 at hx
  rw [eq] at hx
  have zero := gaussianReal_absolutelyContinuous' 0 hv hx
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at zero
  linarith

/-- Chapter 2's simulation with independent standard normal U and residual.
Any medians in the two arms equal the symmetry centers. -/
theorem gaussianExampleMedians (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hx : MeasurePreserving (fun x : ℝ => 1-x) μ μ) :
    let normal := gaussianReal 0 1
    let law := (μ.prod normal).prod normal
    let y := fun (slope intercept : ℝ) (z : (ℝ × ℝ) × ℝ) =>
      (intercept + slope * z.1.1 + 3/10*z.1.2) + z.2
    ∀ (slope intercept c : ℝ), IsMedian law (y slope intercept) c ↔
      c = intercept + slope / 2 := by
  dsimp only
  intro slope intercept c
  have neg : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_neg, ?_⟩
    simpa using (gaussianReal_map_const_mul (μ := 0) (v := 1) (-1))
  have center := medianOfReflection _ (fun z : (ℝ × ℝ) × ℝ =>
    (intercept + slope*z.1.1 + 3/10*z.1.2) + z.2) (by fun_prop)
    (intercept + slope / 2) _ ((hx.prod neg).prod neg) (by intro z; dsimp; ring)
  constructor
  · intro median
    let f := fun z : ℝ × ℝ => intercept + slope*z.1 + 3/10*z.2
    have hf : Measurable f := by dsimp [f]; fun_prop
    exact uniqueMedian _ (fun z : (ℝ × ℝ) × ℝ => f z.1 + z.2)
      ((hf.comp measurable_fst).add measurable_snd)
      (gaussianOutcomeSupport (μ.prod (gaussianReal 0 1)) f hf 1 one_ne_zero) median center
  · rintro rfl
    exact center

/-- With a randomized nondegenerate offer, the observed conditional arm
mean uses the population type distribution. The readout can be either
uptake or the outcome selected by uptake under exclusion and consistency. -/
theorem randomizedOfferMean {I : Type*} [Fintype I] (w value joint : I → ℝ)
    (share : ℝ) (positive : 0 < share) (mass : ∑ i, w i = 1)
    (randomized : ∀ i, joint i = share*w i) :
    (∑ i, joint i*value i)/(∑ i, joint i) = ∑ i, w i*value i := by
  simp_rw [randomized, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mass, mul_one]
  field_simp [positive.ne']

/-- Under monotone uptake the population Wald numerator and denominator
contain only compliers. Nonzero complier mass makes the ratio meaningful. -/
theorem monotoneWald {I : Type*} [Fintype I] (w y0 y1 : I → ℝ) (d0 d1 : I → Bool)
    (monotone : ∀ i, d0 i = true → d1 i = true) :
    (∑ i, w i*((if d1 i then y1 i else y0 i)-(if d0 i then y1 i else y0 i))) /
      (∑ i, w i*((if d1 i then 1 else 0)-(if d0 i then 1 else 0))) =
    (∑ i, w i*(if !d0 i && d1 i then y1 i-y0 i else 0)) /
      (∑ i, w i*(if !d0 i && d1 i then 1 else 0)) := by
  have noDefier (i : I) : (d0 i && !d1 i) = false := by
    cases h : d0 i <;> simp_all
  rw [waldByResponseType]
  simp [noDefier]

/-- Given binary outcome marginals, characterize every attainable share
who gain (Y₀ = 0 and Y₁ = 1) by constructing all four joint masses. -/
theorem binaryGainShareRange (p₀ p₁ gain : ℝ) :
    (∃ n loss both : ℝ, 0 ≤ n ∧ 0 ≤ loss ∧ 0 ≤ both ∧ 0 ≤ gain ∧
      n + loss + gain + both = 1 ∧ loss + both = p₀ ∧ gain + both = p₁) ↔
    max 0 (p₁ - p₀) ≤ gain ∧ gain ≤ min p₁ (1 - p₀) := by
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨n,l,b,hn,hl,hb,hg,hm,h₀,h₁⟩
    exact ⟨⟨hg, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hg,d⟩, ⟨u,v⟩⟩
    exact ⟨1-p₀-gain, p₀-p₁+gain, p₁-gain, by linarith, by linarith,
      by linarith, hg, by ring, by ring, by ring⟩

/-- The left quantile of the individual gain in the uniform-X simulation.
The hypothesis specifies the CDF of Uniform[0,1] on the entire real line. -/
theorem uniformGainQuantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (uniformCDF : ∀ x, μ.real {ω | X ω ≤ x} = max 0 (min x 1))
    (q : ℝ) (hq : q ∈ Set.Ioc 0 1) :
    sInf {t : ℝ | q ≤ μ.real {ω | 1 + 2 * X ω ≤ t}} = 1 + 2*q := by
  have levels : {t : ℝ | q ≤ μ.real {ω | 1 + 2 * X ω ≤ t}} = Set.Ici (1+2*q) := by
    ext t
    change (q ≤ μ.real {ω | 1 + 2 * X ω ≤ t}) ↔ 1+2*q ≤ t
    have event : {ω | 1 + 2 * X ω ≤ t} = {ω | X ω ≤ (t-1)/2} := by
      ext ω
      change (1+2*X ω ≤ t) ↔ X ω ≤ (t-1)/2
      constructor <;> intro h <;> linarith
    rw [event, uniformCDF, le_max_iff, le_min_iff]
    simp only [not_le.mpr hq.1, false_or, hq.2, and_true]
    constructor <;> intro h <;> linarith
  rw [levels, csInf_Ici]

/-- Monotone selection weights order the subgroup and population means.
The sign parameter permits either increasing or decreasing selection. -/
theorem selectionMeanOrder (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (w : ℝ → ℝ) (m s : ℝ) (hx : Integrable (fun x => x-m) μ)
    (hw : Integrable w μ) (hprod : Integrable (fun x => (x-m)*w x) μ)
    (center : ∫ x, x-m ∂μ = 0) (positive : 0 < ∫ x, w x ∂μ)
    (order : ∀ x, 0 ≤ s*((x-m)*(w x-w m))) :
    0 ≤ s * ((∫ x, x*w x ∂μ)/(∫ x, w x ∂μ) - m) := by
  have h : 0 ≤ ∫ x, s*((x-m)*(w x-w m)) ∂μ := integral_nonneg order
  simp_rw [integral_const_mul, mul_sub, integral_sub hprod (hx.mul_const _),
    integral_mul_const, center, zero_mul, sub_zero] at h
  have split : (∫ x, x*w x ∂μ) = (∫ x, (x-m)*w x ∂μ) + m*(∫ x, w x ∂μ) := by
    rw [← integral_const_mul, ← integral_add hprod (hw.const_mul m)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [split, add_div, mul_div_cancel_right₀ _ positive.ne', add_sub_cancel_right,
    ← mul_div_assoc]
  exact div_nonneg h positive.le

/-- Average the chapter's clipped assignment rules over the common law
of U. The offer is randomized with probability one half. -/
theorem selectiveDesignWeights (ν : Measure ℝ) :
    let p := fun (x u : ℝ) => min 1 (max 0 (1/10 + u/5 + 3*x/5))
    let offered := fun x u => min (p x u + 1/2) 1
    let treated := fun x u => (p x u + offered x u)/2
    let complier := fun x u => offered x u - p x u
    (∀ x, Integrable (treated x) ν) → (∀ x, Integrable (complier x) ν) →
    Monotone (fun x => ∫ u, treated x u ∂ν) ∧
      Antitone (fun x => ∫ u, complier x u ∂ν) := by
  intro p offered treated complier ht hc
  have base {x y : ℝ} (h : x ≤ y) (u : ℝ) : p x u ≤ p y u := by
    exact min_le_min_left _ (max_le_max_left _ (show 1/10 + u/5 + 3*x/5 ≤ 1/10 + u/5 + 3*y/5 by linarith))
  constructor
  · intro x y h
    apply integral_mono (ht x) (ht y)
    intro u
    dsimp [treated, offered]
    exact div_le_div_of_nonneg_right
      (add_le_add (base h u) (min_le_min_right _ (add_le_add_right (base h u) _))) (by norm_num)
  · intro x y h
    apply integral_mono (hc y) (hc x)
    intro u
    dsimp [complier, offered]
    rw [complierWindow, complierWindow]
    exact min_le_min_left _ (sub_le_sub_left (base h u) _)

/-- Mixing two compatible joint laws preserves every common observable law.
If the first law never harms, the harm probability scales with the weight
on the second law. The observable can include the baseline and either arm. -/
theorem mixHarmCouplings {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (low high : Measure Ω) (observe : Ω → S) (ho : Measurable observe)
    (same : low.map observe = high.map observe) (harm : Set Ω) (zero : low harm = 0)
    (a b : NNReal) (weights : a + b = 1) :
    (a • low + b • high).map observe = high.map observe ∧
      (a • low + b • high) harm = b • high harm := by
  constructor
  · rw [Measure.map_add _ _ ho, Measure.map_smul, Measure.map_smul,
      same, ← add_smul, weights, one_smul]
  · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, zero, smul_zero, zero_add]

/-- The two observed uptake probabilities alone bound the defier share.
The four response types are always-takers, defiers, compliers and never-takers. -/
theorem defierShareRange (p q d : ℝ) (ordered : p ≤ q) :
    (∃ a c n : ℝ, 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ c ∧ 0 ≤ n ∧
      a+d = p ∧ a+c = q ∧ a+d+c+n = 1) ↔
    0 ≤ d ∧ d ≤ min p (1-q) := by
  constructor
  · rintro ⟨a,c,n,ha,hd,hc,hn,hp,hq,total⟩
    exact ⟨hd, le_min (by linarith) (by linarith)⟩
  · rintro ⟨hd,bound⟩
    obtain ⟨hp,hq⟩ := le_min_iff.mp bound
    exact ⟨p-d,q-p+d,1-q-d,by linarith,hd,by linarith,by linarith,
      by ring,by ring,by ring⟩

/-- Moving mass d into each of the complier and defier groups in a
subpopulation of average gain g preserves the signed Wald contrast but
changes the complier mean by a fraction of that subgroup's gain difference. -/
theorem matchedComplierDefierShift (first d base g : ℝ)
    (positive : 0 < first) (added : 0 ≤ d) :
    let complierTotal := first*base + d*g
    let complierMass := first+d
    (complierTotal-d*g)/(complierMass-d) = base ∧
      complierTotal/complierMass-base = d/(first+d)*(g-base) := by
  dsimp
  constructor
  · simp [positive.ne']
  · field_simp [show first+d ≠ 0 by linarith]
    ring

/-- A sharp upper certificate for the complier mean. At a candidate
endpoint t, the largest centered contribution assigns all feasible extra
compliers to profiles with gain above t. -/
theorem complierMeanUpperCertificate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (gain mass cap : Ω → ℝ) (first base t : ℝ)
    (positive : 0 < first) (feasible : ∀ ω, 0 ≤ mass ω ∧ mass ω ≤ cap ω)
    (hm : Integrable mass μ) (hg : Integrable (fun ω => mass ω * gain ω) μ)
    (he : Integrable (fun ω => cap ω * max (gain ω-t) 0) μ)
    (certificate : first*(base-t) + (∫ ω, cap ω * max (gain ω-t) 0 ∂μ) ≤ 0) :
    (first*base + ∫ ω, mass ω * gain ω ∂μ)/(first + ∫ ω, mass ω ∂μ) ≤ t := by
  have cmp := integral_mono (hg.sub (hm.mul_const t)) he (fun ω => by
    change mass ω * gain ω - mass ω*t ≤ cap ω * max (gain ω-t) 0
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (feasible ω).1).trans
      (mul_le_mul_of_nonneg_right (feasible ω).2 (le_max_right _ _)))
  change (∫ ω, mass ω * gain ω - mass ω * t ∂μ) ≤ _ at cmp
  rw [integral_sub hg (hm.mul_const t), integral_mul_const] at cmp
  apply (div_le_iff₀ (add_pos_of_pos_of_nonneg positive
    (integral_nonneg (fun ω => (feasible ω).1)))).2
  linarith

/-- A zero of the upper certificate is attained by a measurable
threshold allocation, including when gains have an atom at the threshold. -/
theorem complierMeanThresholdAttains {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (gain cap : Ω → ℝ) (first base t : ℝ)
    (positive : 0 < first) (nonneg : ∀ ω, 0 ≤ cap ω) (meas : Measurable gain)
    (hc : Integrable cap μ) (hg : Integrable (fun ω => cap ω * gain ω) μ)
    (root : first*(base-t) + (∫ ω, cap ω * max (gain ω-t) 0 ∂μ) = 0) :
    let mass := {ω | t < gain ω}.indicator cap
    (∀ ω, 0 ≤ mass ω ∧ mass ω ≤ cap ω) ∧
    (first*base + ∫ ω, mass ω * gain ω ∂μ)/(first + ∫ ω, mass ω ∂μ) = t := by
  intro mass
  have hs : MeasurableSet {ω | t < gain ω} := measurableSet_lt measurable_const meas
  have feasible (ω) : 0 ≤ mass ω ∧ mass ω ≤ cap ω := by
    by_cases h : t < gain ω <;> simp [mass, Set.indicator, h, nonneg]
  have hm : Integrable mass μ := hc.indicator hs
  have hmg : Integrable (fun ω => mass ω * gain ω) μ := by
    convert hg.indicator hs using 1
    funext ω
    by_cases h : t < gain ω <;> simp [mass, Set.indicator, h]
  have eq (ω) : cap ω * max (gain ω-t) 0 = mass ω * gain ω - mass ω*t := by
    by_cases h : t < gain ω
    · simp [mass, Set.indicator, h, max_eq_left (sub_nonneg.mpr h.le), mul_sub]
    · simp [mass, Set.indicator, h, max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  simp_rw [eq] at root
  rw [integral_sub hmg (hm.mul_const t), integral_mul_const] at root
  refine ⟨feasible, (div_eq_iff (add_pos_of_pos_of_nonneg positive
    (integral_nonneg (fun ω => (feasible ω).1))).ne').2 ?_⟩
  linarith

/-- Closed form and uniqueness of the upper endpoint for the chapter's
uniform gain distribution. This includes zero local capacity for defiers. -/
theorem uniformComplierEndpoint (s h : ℝ) (hs : 0 < s) (hh : 0 ≤ h) :
    let a := Real.sqrt (s+h)
    let b := Real.sqrt s
    let endpoint := 2 + (a-b)/(a+b)
    endpoint ∈ Set.Icc (2 : ℝ) 3 ∧
      ∀ t ∈ Set.Icc (2 : ℝ) 3, s*(2-t)+h*(3-t)^2/4 = 0 ↔ t = endpoint := by
  intro a b endpoint
  have hb : 0 < b := Real.sqrt_pos.2 hs
  have hab : b ≤ a := Real.sqrt_le_sqrt (by linarith)
  have den : 0 < a+b := by linarith
  have ha2 : a^2 = s+h := Real.sq_sqrt (by linarith)
  have hb2 : b^2 = s := Real.sq_sqrt hs.le
  have range : endpoint ∈ Set.Icc (2 : ℝ) 3 := by
    change 2 ≤ 2+(a-b)/(a+b) ∧ 2+(a-b)/(a+b) ≤ 3
    have lo := div_nonneg (sub_nonneg.mpr hab) den.le
    have hi : (a-b)/(a+b) ≤ 1 := (div_le_one den).2 (by linarith)
    constructor <;> linarith
  have root : s*(2-endpoint)+h*(3-endpoint)^2/4 = 0 := by
    dsimp only [endpoint]
    field_simp [den.ne']
    rw [show h = a^2-b^2 by linarith, ← hb2]
    ring
  refine ⟨range, fun t ht => ⟨fun rt => ?_, fun e => e ▸ root⟩⟩
  have factor : (t-endpoint)*(h*(t+endpoint-6)-4*s) = 0 := by
    calc
      (t-endpoint)*(h*(t+endpoint-6)-4*s) =
      4*(s*(2-t)+h*(3-t)^2/4)-4*(s*(2-endpoint)+h*(3-endpoint)^2/4) := by ring
      _ = 0 := by rw [rt, root]; ring
  have neg := mul_nonpos_of_nonneg_of_nonpos hh (show t+endpoint-6 ≤ 0 by linarith [ht.2, range.2])
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (by linarith))

/-- For X uniform on [0,1] the centered positive gain has this exact
mean. Split the integral where the linear gain crosses the threshold. -/
theorem uniformGainExcess (t : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 3) :
    (∫ x in (0 : ℝ)..1, max (1+2*x-t) 0) = (3-t)^2/4 := by
  let cut := (t-1)/2
  have lo : 0 ≤ cut := by dsimp [cut]; linarith [ht.1]
  have hi : cut ≤ 1 := by dsimp [cut]; linarith [ht.2]
  have cont : Continuous (fun x : ℝ => max (1+2*x-t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable 0 cut) (cont.intervalIntegrable cut 1)]
  have left : (∫ x in (0 : ℝ)..cut, max (1+2*x-t) 0) = ∫ _ in (0 : ℝ)..cut, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le lo] at hx
    exact max_eq_right (by dsimp [cut] at hx; linarith [hx.2])
  have right : (∫ x in cut..1, max (1+2*x-t) 0) = ∫ x in cut..1, ((1-t)+2*x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hi] at hx
    change max (1+2*x-t) 0 = (1-t)+2*x
    rw [max_eq_left (by dsimp [cut] at hx; linarith [hx.1])]
    ring
  have intLin : IntervalIntegrable (fun x : ℝ => 2*x) volume cut 1 := (show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _
  rw [left, right, intervalIntegral.integral_add (f := fun _ : ℝ => 1-t) (g := fun x : ℝ => 2*x) (continuous_const.intervalIntegrable _ _) intLin]
  rw [intervalIntegral.integral_const_mul (r := (2 : ℝ)) (f := fun x : ℝ => x), integral_id]
  simp [intervalIntegral.integral_const_mul, integral_id, cut]
  ring

/-- Mixing two feasible defier allocations attains every intermediate
complier mean. The mixing weight accounts for different complier shares. -/
theorem complierMeanInterval (c₀ c₁ t₀ t₁ t : ℝ) (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (order : t₀ < t₁) (target : t ∈ Set.Icc t₀ t₁) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1,
      ((1-p)*c₀*t₀ + p*c₁*t₁) / ((1-p)*c₀+p*c₁) = t := by
  let a := c₀*(t-t₀)
  let b := c₁*(t₁-t)
  have ha : 0 ≤ a := mul_nonneg h₀.le (sub_nonneg.mpr target.1)
  have hb : 0 ≤ b := mul_nonneg h₁.le (sub_nonneg.mpr target.2)
  have pos : 0 < a+b := by
    rcases eq_or_lt_of_le target.1 with e | lt
    · subst t
      exact add_pos_of_nonneg_of_pos ha (mul_pos h₁ (sub_pos.mpr order))
    · exact add_pos_of_pos_of_nonneg (mul_pos h₀ (sub_pos.mpr lt)) hb
  have ratio : 1-a/(a+b) = b/(a+b) := by field_simp
  refine ⟨a/(a+b),⟨div_nonneg ha pos.le,(div_le_one pos).2 (by linarith)⟩,?_⟩
  rw [ratio]
  have mass : 0 < b*c₀+a*c₁ := by
    rcases hb.eq_or_lt with eq | lt
    · have : 0 < a := by linarith
      positivity
    · positivity
  apply (div_eq_iff (show b/(a+b)*c₀+a/(a+b)*c₁ ≠ 0 by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact (div_pos mass pos).ne')).2
  field_simp [pos.ne']
  dsimp [a,b]
  ring

end CausalEconometrics.Estimands
