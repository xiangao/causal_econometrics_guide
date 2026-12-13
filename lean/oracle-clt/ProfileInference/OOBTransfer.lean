import ProfileInference.OOBStable

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.BLP.OOB
open ATT Influence
noncomputable section
variable {Z Ω I : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F : ℕ → ℕ → Ω → ℝ}

variable [Fintype I] [DecidableEq I] (M : Model μ I) (A : Series μ)

def column (k : I) : Column Z := ⟨M.x k,M.mx k,M.unit k⟩

def gap (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  Real.sqrt n * scoreMean n (fun i => |M.delta U F n i t - (A.one n i).eval U t|)

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem gapMean (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) (k : I) (n : ℕ) (t : Ω) :
    |M.shift U F k n t - (A.weighted (column M k)).scaled U n t| ≤ gap M A U F n t := by
  simp only [Model.shift,Series.scaled,gap,scoreMean,← mul_sub,← sub_div,abs_mul,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  change |M.x k (U i t)*M.delta U F n i t - M.x k (U i t)*(A.one n i).eval U t| ≤ _
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (M.unit _ _)

theorem squareBound (n : ℕ) (x y : ℕ → ℝ) :
    scoreMean n (fun i => x i ^ 2) ≤
      2 * scoreMean n (fun i => y i ^ 2) +
      2 * (Real.sqrt n * scoreMean n (fun i => |x i - y i|))^2 := by
  have e : (Real.sqrt n * scoreMean n (fun i => |x i - y i|))^2 =
      (∑ i ∈ Finset.range n, |x i - y i|)^2 / n := by
    rw [scoreMean,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_pow]
    by_cases h : n = 0
    · simp [h]
    field_simp
  rw [e,scoreMean,scoreMean,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range n)
    (fun i _ => abs_nonneg (x i-y i))
  simp only [sq_abs] at h
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (x i-2*y i)]

/-- The discrepancy between the actual and reference scores may use all
subjects. Only its scaled mean absolute size is restricted. -/
structure Stable (P : Measure Ω) (U : ℕ → Ω → Z) (F : ℕ → ℕ → Ω → ℝ) : Prop where
  meas : ∀ n i, Measurable (F n i)
  moments : A.Moments P U
  deletion : Tendsto (A.budget P U) atTop (𝓝 0)
  drift : ∀ k, Tendsto ((A.weighted (column M k)).bias P U) atTop (𝓝 0)
  actual : TendstoInMeasure P (gap M A U F) atTop 0

variable {M A}

theorem Stable.first (h : Stable M A P U F) (s : Sample P μ U) (k : I) :
    TendstoInMeasure P (M.shift U F k) atTop 0 := by
  let w := column M k
  have ref := Series.scaledLimit s (Series.momentsWeight w s h.moments)
    (Series.budgetWeight w s h.moments h.deletion) (h.drift k)
  apply pairLimit ref h.actual
  · intro n
    have mx := M.mx
    have ms := M.ms
    have mu := s.meas
    have mf := h.meas
    unfold Model.shift Model.delta scoreMean
    fun_prop
  filter_upwards with t
  intro ns _ c a
  have lo := c.sub a
  have hi := c.add a
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro j
    dsimp [w]; linarith [(abs_le.mp (gapMean M A U F k (ns j) t)).1]
  intro j
  exact sub_le_iff_le_add'.mp (abs_le.mp (gapMean M A U F k (ns j) t)).2

omit [IsProbabilityMeasure μ] in
theorem Stable.second (h : Stable M A P U F) (s : Sample P μ U) :
    smallSquare P (fun i => M.score ∘ U i) F := by
  apply pairLimit (Series.squareLimit h.moments h.deletion) h.actual
  · intro n
    have ms := M.ms
    have mu := s.meas
    have mf := h.meas
    simp only [scoreMean,Function.comp_apply]
    fun_prop
  filter_upwards with t
  intro ns _ c a
  have upper := (c.const_mul 2).add ((a.pow 2).const_mul 2)
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
  · exact fun _ => by simp only [scoreMean]; positivity
  exact fun j => squareBound (ns j) (fun i => M.delta U F (ns j) i t)
    (fun i => (A.one (ns j) i).eval U t)

theorem Stable.approx (h : Stable M A P U F) (s : Sample P μ U) : M.Approx P U F :=
  ⟨h.meas,h.first s,h.second s⟩

end
end CausalEconometrics.BLP.OOB
