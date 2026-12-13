import ProfileInference.GatesCount

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

def Rare (P : Measure Ω) (D : ℕ → Set Ω) :=
  Tendsto (fun n => P.real (D n)) atTop (𝓝 0)

omit [IsProbabilityMeasure P] in
theorem Rare.union {D E : ℕ → Set Ω} (d : Rare P D) (e : Rare P E) :
    Rare P (fun n => D n ∪ E n) := by
  unfold Rare at *
  have lim := d.add e
  rw [add_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le _ _)

variable {S τ : Z → ℝ} {A : Tail μ S τ}

/-- An interior empirical quantile. Ties can be split in any way
compatible with the share condition. No convergence of the cutoff is assumed. -/
structure Sorting (P : Measure Ω) (U : ℕ → Ω → Z) {S τ : Z → ℝ} (A : Tail μ S τ) where
  flag : ℕ → ℕ → Ω → ℝ
  cut : ℕ → Ω → ℝ
  pred : ℕ → ℕ → Ω → ℝ
  mf : ∀ n i, Measurable (flag n i)
  mc : ∀ n, Measurable (cut n)
  unit : ∀ n i t, flag n i t ∈ Set.Icc (0:ℝ) 1
  calibration : TendstoInMeasure P (fun (n : ℕ) t => Real.sqrt n*(avg flag n t-A.p)) atTop 0
  below : ∀ z, τ z < A.c → A.mark z = 1
  above : ∀ z, A.c < τ z → A.mark z = 0
  low : ∀ n i t, i < n → pred n i t < cut n t → flag n i t = 1
  high : ∀ n i t, i < n → cut n t < pred n i t → flag n i t = 0
  r : ℕ → ℝ
  pos : ∀ n, 0 ≤ r n
  vanish : Tendsto r atTop (𝓝 0)
  rate : Tendsto (fun (n : ℕ) => Real.sqrt n * r n) atTop atTop
  fast : Tendsto (fun (n : ℕ) => Real.sqrt n * (r n)^2) atTop (𝓝 0)
  bad : ℕ → Set Ω
  mb : ∀ n, MeasurableSet (bad n)
  rare : Rare P bad
  uniform : ∀ n i t, i < n → t ∉ bad n → |pred n i t - τ (U i t)| ≤ r n
  slope : ∀ᶠ n in atTop, cdf μ τ (A.c-6*r n) ≤ A.p-2*r n ∧
    A.p+2*r n ≤ cdf μ τ (A.c+6*r n)
  density : ∀ᶠ n in atTop, μ.real (Selection.near τ A.c (8*r n)) ≤ 16*r n

namespace Sorting
variable (R : Sorting P U A)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem cutBound (n : ℕ) (t : Ω) (good : t ∉ R.bad n)
    (mass : |avg R.flag n t - A.p| < R.r n)
    (lo : share U τ (A.c-6*R.r n) n t < A.p-R.r n)
    (hi : A.p+R.r n < share U τ (A.c+6*R.r n) n t) :
    |R.cut n t-A.c| ≤ 7*R.r n := by
  rw [abs_lt] at mass
  rw [abs_le]
  constructor
  · by_contra! h
    apply (show share U τ (A.c-6*R.r n) n t < avg R.flag n t by linarith).not_ge
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine Finset.sum_le_sum fun i hi => ?_
    have i' := Finset.mem_range.mp hi
    have u := abs_le.mp (R.uniform n i t i' good)
    unfold left
    split
    · exact (R.unit n i t).2
    rw [R.high n i t i' (by linarith)]
  by_contra! h
  apply (show avg R.flag n t < share U τ (A.c+6*R.r n) n t by linarith).not_ge
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i hi => ?_
  have i' := Finset.mem_range.mp hi
  have u := abs_le.mp (R.uniform n i t i' good)
  unfold left
  split
  · rw [R.low n i t i' (by linarith)]
  exact (R.unit n i t).1

def fail (n : ℕ) := {t | 7*R.r n < |R.cut n t-A.c|}

omit [IsProbabilityMeasure μ] in
theorem cutRare (s : Sample P μ U) : Rare P R.fail := by
  have a : Rare P (fun n => {t | 1 ≤ |Real.sqrt n * (avg R.flag n t - A.p)|}) := by
    simpa only [Rare,Real.dist_eq,Pi.zero_apply,sub_zero] using
      (tendstoInMeasure_iff_measureReal_dist.mp R.calibration) 1 zero_lt_one
  have b := countRare s A.mt (fun n => A.c-6*R.r n) R.r R.rate
  have c := countRare s A.mt (fun n => A.c+6*R.r n) R.r R.rate
  have h := ((R.rare.union a).union b).union c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [R.slope,R.rate.eventually (eventually_ge_atTop 1)] with n slope rate
  refine measureReal_mono ?_
  intro t ht
  by_contra e
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] at e
  obtain ⟨⟨⟨good,cal⟩,lo⟩,hi⟩ := e
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at cal
  rw [abs_lt] at lo hi
  apply (R.cutBound n t good _ _ _).not_gt ht
  · by_contra! m
    exact cal.not_ge (rate.trans (mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg _)))
  · linarith
  · linarith

end Sorting

end
end CausalEconometrics.Gates
