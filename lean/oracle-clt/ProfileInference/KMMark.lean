import ProfileInference.KMBracket

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
namespace CausalEconometrics.KM
noncomputable section

open Influence

def count (y w t : ℝ) (b : Bool) :=
  if b then (if y ≤ t then w else 0) else (if y < t then w else 0)

theorem orderedCount {y w : ℝ} (p : 0 ≤ w) : Ordered (count y w) := by
  constructor
  · intro t
    simp only [count,Bool.false_eq_true,↓reduceIte]
    split_ifs <;> linarith
  intro t u h
  simp only [count,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> linarith

def empirical (n : ℕ) (y w : ℕ → ℝ) : Curve :=
  fun t b => scoreMean n (fun i => count (y i) (w i) t b)

theorem empOrder (n : ℕ) {y w : ℕ → ℝ} (p : ∀ i, 0 ≤ w i) :
    Ordered (empirical n y w) := by
  unfold empirical scoreMean
  constructor
  · intro t
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => (orderedCount (p i)).1 t) (Nat.cast_nonneg _)
  intro t u h
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => (orderedCount (p i)).2 t u h) (Nat.cast_nonneg _)

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) (y w : Z → ℝ)

def law : Curve := fun t b => ∫ z, count (y z) (w z) t b ∂P

variable {P y w}

theorem markMeas (m : Measurable y) (a : Measurable w) (t : ℝ) (b : Bool) :
    Measurable (fun z => count (y z) (w z) t b) := by
  cases b <;> simp only [count,Bool.false_eq_true,↓reduceIte]
  · exact Measurable.ite (measurableSet_lt m measurable_const) a measurable_const
  exact Measurable.ite (measurableSet_le m measurable_const) a measurable_const

theorem markInt (m : Measurable y) (i : Integrable w P) (t : ℝ) (b : Bool) :
    Integrable (fun z => count (y z) (w z) t b) P := by
  cases b
  · exact i.indicator (measurableSet_lt m (measurable_const (a := t)))
  exact i.indicator (measurableSet_le m (measurable_const (a := t)))

theorem lawOrder (m : Measurable y) (i : Integrable w P) (p : ∀ z, 0 ≤ w z) :
    Ordered (law P y w) := by
  constructor
  · intro t
    exact integral_mono (markInt m i _ _) (markInt m i _ _) fun z => (orderedCount (p z)).1 t
  intro t u h
  exact integral_mono (markInt m i _ _) (markInt m i _ _) fun z => (orderedCount (p z)).2 t u h

theorem sides (m : Measurable y) (i : Integrable w P) (t : ℝ) (b : Bool) :
    Tendsto (fun x => law P y w x false)
      (if b then 𝓝[>] t else 𝓝[<] t) (𝓝 (law P y w t b)) := by
  have lim (z) : ∀ᶠ x in (if b then 𝓝[>] t else 𝓝[<] t),
      count (y z) (w z) x false = count (y z) (w z) t b := by
    cases b <;> simp only [count,Bool.false_eq_true,↓reduceIte]
    · by_cases h : y z < t
      · filter_upwards [(eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds] with x hx
        simp [h,hx]
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [h,not_lt.mpr (le_trans (le_of_lt (show x < t from hx)) (le_of_not_gt h))]
    by_cases h : y z ≤ t
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp [h,h.trans_lt (show t < x from hx)]
    filter_upwards [(eventually_lt_nhds (lt_of_not_ge h)).filter_mono nhdsWithin_le_nhds] with x hx
    simp [h,hx.not_gt]
  unfold law
  have cnt : IsCountablyGenerated (if b then 𝓝[>] t else 𝓝[<] t) := by split <;> infer_instance
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖w z‖)
    (Eventually.of_forall fun x => (markInt m i x false).aestronglyMeasurable) _ i.norm
  · exact Eventually.of_forall fun z => tendsto_const_nhds.congr' (EventuallyEq.symm (lim z))
  exact Eventually.of_forall fun x => Eventually.of_forall fun z => by
    simp only [count,Bool.false_eq_true,↓reduceIte]; split <;> simp

end
end CausalEconometrics.KM
