import ProfileInference.GatesCut

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}
variable {S τ : Z → ℝ} {A : Tail μ S τ}
namespace Selection
variable (L : Selection P A)

def near (τ : Z → ℝ) (c w : ℝ) := {z | |τ z-c| ≤ w}

structure Band (U : ℕ → Ω → Z) where
  width : ℕ → ℝ
  pos : ∀ n, 0 ≤ width n
  bad : ℕ → Set Ω
  mb : ∀ n, MeasurableSet (bad n)
  rare : Tendsto (fun n => P.real (bad n)) atTop (𝓝 0)
  mass : Tendsto (fun n => μ.real (near τ A.c (width n))) atTop (𝓝 0)
  fast : Tendsto (fun (n : ℕ) => Real.sqrt n * width n * μ.real (near τ A.c (width n)))
    atTop (𝓝 0)
  switch : ∀ n i t, i < n → t ∉ bad n → L.move U n i t ≠ 0 → |τ (U i t)-A.c| ≤ width n

variable {L}
namespace Band
variable (B : L.Band U)

def chance (n : ℕ) := μ.real (near τ A.c (B.width n))
def mark (n i : ℕ) (t : Ω) := (near τ A.c (B.width n)).indicator (fun _ => (1:ℝ)) (U i t)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem setMeas (n : ℕ) : MeasurableSet (near τ A.c (B.width n)) :=
  measurableSet_le (show Measurable (fun z => |τ z-A.c|) by have m := A.mt; fun_prop) measurable_const

omit [IsProbabilityMeasure μ] in
theorem markInt (s : Sample P μ U) (n i : ℕ) : Integrable (B.mark n i) P ∧
    (∫ t, B.mark n i t ∂P) = B.chance n := by
  let W := near τ A.c (B.width n)
  have m : MeasurableSet (U i ⁻¹' W) := (s.meas i) (B.setMeas n)
  have eq : B.mark n i = (U i ⁻¹' W).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases h : U i t ∈ W <;> simp [mark,Set.indicator,W] at h ⊢ <;> simp [h]
  rw [eq,integral_indicator_const _ m,smul_eq_mul,mul_one]
  refine ⟨(integrable_const _).indicator m,?_⟩
  exact congrArg ENNReal.toReal ((s.law i).measure_eq (p := fun z => z ∈ W) (B.setMeas n))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem markNN (n i : ℕ) (t : Ω) : 0 ≤ B.mark n i t :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

def major (n : ℕ) (t : Ω) := Real.sqrt n * B.width n * avg B.mark n t

omit [IsProbabilityMeasure μ] in
theorem majorSmall (s : Sample P μ U) : TendstoInMeasure P B.major atTop 0 := by
  have nn (n t) : 0 ≤ B.major n t := mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (B.pos n))
    (div_nonneg (Finset.sum_nonneg fun i _ => B.markNN n i t) (Nat.cast_nonneg _))
  apply BLP.OOB.tail nn _ _ B.fast
  · intro ε p
    exact ⟨ε,p,fun n t h => by rwa [abs_of_nonneg (nn n t)] at h⟩
  · exact fun n => ((integrable_finsetSum (Finset.range n)
      (fun i _ => (B.markInt s n i).1)).div_const _).const_mul _
  intro n
  unfold major avg scoreMean
  rw [integral_const_mul,integral_div,integral_finsetSum _ (fun i _ => (B.markInt s n i).1)]
  simp only [(B.markInt s n _).2,Finset.sum_const,Finset.card_range,nsmul_eq_mul,chance]
  by_cases hn : n = 0
  · simp [hn]
  field_simp; exact le_rfl

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem signalBound (n : ℕ) (t : Ω) (good : t ∉ B.bad n) :
    Real.sqrt n * scoreMean n (fun i => |L.signal U n i t|) ≤ B.major n t := by
  rw [major,avg,scoreMean,scoreMean,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro i hi
  by_cases h : L.move U n i t = 0
  · simpa only [signal,h,zero_mul,abs_zero] using mul_nonneg (B.pos n) (B.markNN n i t)
  have e := B.switch n i t (Finset.mem_range.mp hi) good h
  have w : B.mark n i t = 1 := Set.indicator_of_mem (show U i t ∈ near τ A.c (B.width n) from e) _
  rw [w,mul_one,signal,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (L.moveUnit _ _ _ _)).trans e

omit [IsProbabilityMeasure μ] in
theorem smallSignal (s : Sample P μ U) (B : L.Band U) : Small P (L.signal U) := by
  have mf := L.mf
  have mm := A.mm
  have mt := A.mt
  have mu := s.meas
  apply ofAbsolute (F := L.signal U) (fun n i => by unfold signal move; fun_prop)
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε pos
  have lim := B.rare.add ((tendstoInMeasure_iff_measureReal_dist.mp (B.majorSmall s)) ε pos)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => measureReal_nonneg) (fun n => le_trans (measureReal_mono ?_) (measureReal_union_le _ _))
  intro t ht
  by_cases h : t ∈ B.bad n
  · exact Or.inl h
  right
  simp only [Set.mem_ofPred_eq,Real.dist_eq,Pi.zero_apply,sub_zero] at ht ⊢
  rw [abs_of_nonneg (by unfold scoreMean; positivity)] at ht
  exact (ht.trans (B.signalBound n t h)).trans (le_abs_self _)

end Band

end Selection

end
end CausalEconometrics.Gates
