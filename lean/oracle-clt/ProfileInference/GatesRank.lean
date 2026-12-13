import ProfileInference.GatesOrder
import ProfileInference.GatesVariance

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

variable {S τ : Z → ℝ} {A : Tail μ S τ}

namespace Sorting
variable (R : Sorting P U A)

omit [IsProbabilityMeasure μ] in
theorem consistent (s : Sample P μ U) :
    TendstoInMeasure P (fun n t => R.cut n t - A.c) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (R.cutRare s)
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  have h := R.vanish.const_mul 7
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds pos)] with n hn
  refine measureReal_mono ?_
  intro t ht
  simp only [Set.mem_ofPred_eq,Real.dist_eq,Pi.zero_apply,sub_zero] at ht
  exact lt_of_lt_of_le hn ht

def selection (s : Sample P μ U) : Selection P A where
  flag := R.flag
  cut := R.cut
  mf := R.mf
  mc := R.mc
  unit := R.unit
  calibration := R.calibration
  consistent := R.consistent s

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem localized (n i : ℕ) (t : Ω) (hi : i < n) (good : t ∉ R.bad n ∪ R.fail n)
    (switch : R.flag n i t - A.mark (U i t) ≠ 0) : |τ (U i t)-A.c| ≤ 8*R.r n := by
  simp only [Set.mem_union,fail,Set.mem_ofPred_eq,not_or,not_lt,abs_le] at good
  have h := abs_le.mp (R.uniform n i t hi good.1)
  have r := R.pos n
  rw [abs_le]
  constructor <;> by_contra! b <;> apply switch
  · rw [R.below _ (by linarith),R.low n i t hi (by linarith),sub_self]
  rw [R.above _ (by linarith),R.high n i t hi (by linarith),sub_self]

def band (s : Sample P μ U) : (R.selection s).Band U where
  width := fun n => 8*R.r n
  pos := fun n => mul_nonneg (by norm_num) (R.pos n)
  bad := fun n => R.bad n ∪ R.fail n
  mb := fun n => (R.mb n).union (measurableSet_lt measurable_const
    (show Measurable (fun t => |R.cut n t - A.c|) by have mc := R.mc; fun_prop))
  rare := R.rare.union (R.cutRare s)
  mass := by
    have lim := R.vanish.const_mul 16
    rw [mul_zero] at lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun _ => measureReal_nonneg) R.density
  fast := by
    have lim := R.fast.const_mul 128
    rw [mul_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
    · filter_upwards with n
      have p := R.pos n
      exact mul_nonneg (by positivity) measureReal_nonneg
    filter_upwards [R.density] with n h
    have p := R.pos n
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.sqrt n * (8*R.r n))).trans
      (le_of_eq (by ring))
  switch := R.localized

def accuracy (s : Sample P μ U) (mf : ∀ n i, Measurable (F n i))
    (fit : Small P ((R.selection s).fit U F))
    (res : (R.selection s).Residuals U) : (R.selection s).Accuracy U F :=
  ⟨mf,fit,R.band s,res⟩

end Sorting

/-- Rounding cumulative counts by at most one observation is enough. -/
theorem calibrated {p : ℝ}
    (rounding : ∀ n t, |(∑ i ∈ Finset.range n, J n i t) - n*p| ≤ 1) :
    TendstoInMeasure P (fun (n : ℕ) t => Real.sqrt n * (avg J n t - p)) atTop 0 := by
  have lim : TendstoInMeasure P (fun (n : ℕ) _ => (Real.sqrt n)⁻¹) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ =>
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  apply squeeze lim
  intro n t
  by_cases hn : n = 0
  · simp [hn]
  have eq : Real.sqrt n * (avg J n t - p) =
      ((∑ i ∈ Finset.range n, J n i t) - n*p) / Real.sqrt n := by
    unfold avg scoreMean
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [eq,abs_div,abs_of_nonneg (Real.sqrt_nonneg _),← one_div]
  exact div_le_div_of_nonneg_right (rounding n t) (Real.sqrt_nonneg _)

/-- At the two endpoints membership never changes. -/
def Selection.endpoint {L : Selection P A} (mf : ∀ n i, Measurable (F n i))
    (fit : Small P (L.fit U F)) (same : ∀ n i t, L.flag n i t = A.mark (U i t))
    (atom : μ.real (Selection.near τ A.c 0) = 0) : L.Accuracy U F where
  meas := mf
  estimate := fit
  band := {
    width := fun _ => 0
    pos := fun _ => le_rfl
    bad := fun _ => ∅
    mb := fun _ => MeasurableSet.empty
    rare := by simp
    mass := by simp [atom]
    fast := by simp
    switch := fun n i t _ _ h => by simp [move,same] at h }
  residuals := {
    V := 0
    pos := le_rfl
    lp := fun n i => by
      have e : L.noise U n i = 0 := by ext t; simp [noise,move,same]
      rw [e]
      exact MemLp.zero
    diag := by intros; simp [noise,move,same]
    off := by intros; simp [noise,move,same] }

end
end CausalEconometrics.Gates
