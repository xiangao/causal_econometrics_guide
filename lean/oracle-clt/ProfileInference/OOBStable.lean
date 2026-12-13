import ProfileInference.OOBLimit

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

structure Column (Z : Type*) [MeasurableSpace Z] where
  x : Z → ℝ
  mx : Measurable x
  unit : ∀ z, |x z| ≤ 1

variable (w : Column Z)

omit [IsProbabilityMeasure P] in
theorem weightedLp {g : Ω → ℝ} (lp : MemLp g 2 P) {u : Ω → Z} (m : Measurable u) :
    MemLp (fun t => w.x (u t) * g t) 2 P := by
  apply lp.mono (((w.mx.comp m).aestronglyMeasurable).mul lp.aestronglyMeasurable)
  filter_upwards with t
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (w.unit _)

omit [IsProbabilityMeasure P] in
theorem weightedRisk {g : Ω → ℝ} (lp : MemLp g 2 P) {u : Ω → Z} (m : Measurable u) :
    risk P (fun t => w.x (u t) * g t) ≤ risk P g := by
  apply integral_mono (weightedLp w lp m).integrable_sq lp.integrable_sq
  intro t
  have e := mul_le_of_le_one_left (abs_nonneg (g t)) (w.unit (u t))
  simpa only [← abs_mul,sq_abs] using pow_le_pow_left₀
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) e 2

variable {i : ℕ}
def Rule.weighted (R : Rule μ i) (w : Column Z) : Rule μ i where
  train := R.train
  out := R.out
  d b z := w.x z * R.d b z
  meas := (w.mx.comp measurable_snd).mul R.meas
  lp b := weightedLp w (R.lp b) measurable_id

namespace Series
variable (A : Series μ)
def weighted (w : Column Z) : Series μ where
  one n i := (A.one n i).weighted w
  two n i j := (A.two n i j).weighted w
  omitOther := A.omitOther

variable {A}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem momentsWeight (s : Sample P μ U) (m : A.Moments P U) :
    (A.weighted w).Moments P U :=
  ⟨fun n i => weightedLp w (m.single n i) (s.meas i),
    fun n i j => weightedLp w (m.deleted n i j) (s.meas i)⟩

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem budgetWeight (s : Sample P μ U) (m : A.Moments P U)
    (v : Tendsto (A.budget P U) atTop (𝓝 0)) :
    Tendsto ((A.weighted w).budget P U) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v ?_ ?_
  · intro n
    unfold budget
    apply div_nonneg _ (Nat.cast_nonneg _)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    unfold cost risk
    split <;> exact integral_nonneg fun _ => sq_nonneg _
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  unfold cost
  split
  · exact weightedRisk w (m.single n i) (s.meas i)
  have b := weightedRisk w ((m.single n i).sub (m.deleted n i j)) (s.meas i)
  simp only [risk,Pi.sub_apply,mul_sub] at b
  exact b

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem fluctGap (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :
    |A.scaled U n t - A.fluct U n t| ≤ A.absolute U n t := by
  simp only [scaled,fluct,absolute,Rule.noise,Pi.sub_apply,scoreMean,
    Finset.sum_sub_distrib,← mul_sub,← sub_div,sub_sub_cancel,abs_mul,
    abs_div,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

theorem scaledLimit (s : Sample P μ U) (m : A.Moments P U)
    (v : Tendsto (A.budget P U) atTop (𝓝 0))
    (b : Tendsto (A.bias P U) atTop (𝓝 0)) : TendstoInMeasure P (A.scaled U) atTop 0 := by
  apply pairLimit (centeredLimit s m v) (absoluteLimit s m b)
  · intro n
    have me (i) := (A.one n i).evalMeas s
    unfold scaled scoreMean
    fun_prop
  filter_upwards with t
  intro k _ c a
  have lo := c.sub a
  have hi := c.add a
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro j
    linarith [(abs_le.mp (fluctGap (A := A) U (k j) t)).1]
  intro j
  linarith [(abs_le.mp (fluctGap (A := A) U (k j) t)).2]

end Series

end
end CausalEconometrics.BLP.OOB
