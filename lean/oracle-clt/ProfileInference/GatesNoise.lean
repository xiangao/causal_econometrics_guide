import ProfileInference.GatesBand

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix
namespace CausalEconometrics.Gates
open ATT Influence
noncomputable section
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  {μ : Measure Z} {P : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {U : ℕ → Ω → Z} {F J : ℕ → ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem orthogonalSum (n : ℕ) (g : ℕ → Ω → ℝ)
    (lp : ∀ i, MemLp (g i) 2 P)
    (off : ∀ i j, i < n → j < n → i ≠ j → ∫ t, g i t * g j t ∂P = 0) :
    Integrable (fun t => (Real.sqrt n * scoreMean n (fun i => g i t))^2) P ∧
    (∫ t, (Real.sqrt n * scoreMean n (fun i => g i t))^2 ∂P) =
      (∑ i ∈ Finset.range n, ∫ t, (g i t)^2 ∂P) / n := by
  let l := Finset.range n
  have ij (i j) : Integrable (fun t => g i t * g j t) P :=
    (lp i).integrable_mul (lp j)
  have row (i) := integrable_finsetSum l (fun j _ => ij i j)
  have mat := integrable_finsetSum l (fun i _ => row i)
  have eq (t) : (Real.sqrt n * scoreMean n (fun i => g i t))^2 =
      (∑ i ∈ l, ∑ j ∈ l, g i t * g j t)/n := by
    change (Real.sqrt n * ((∑ i ∈ l, g i t) / n))^2 = _
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_pow,sq (∑ i ∈ l, g i t)]
    simp only [Finset.sum_mul,Finset.mul_sum]
    by_cases h : n = 0
    · simp [h]
    field_simp
    rw [Finset.sum_comm]
  simp_rw [eq]
  refine ⟨mat.div_const _,?_⟩
  rw [integral_div,integral_finsetSum l (fun i _ => row i)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum l (fun j _ => ij i j),Finset.sum_eq_single_of_mem i hi]
  · simp only [sq]
  intro j hj ne
  exact off i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ne.symm

variable {S τ : Z → ℝ} {A : Tail μ S τ}
namespace Selection
variable (L : Selection P A)

/-- Moment implications of conditionally uncorrelated score
noise with bounded conditional second moment given the ranking inputs. -/
structure Residuals (U : ℕ → Ω → Z) where
  V : ℝ
  pos : 0 ≤ V
  lp : ∀ n i, MemLp (L.noise U n i) 2 P
  diag : ∀ n i, i < n → (∫ t, (L.noise U n i t)^2 ∂P) ≤
    V * ∫ t, (L.move U n i t)^2 ∂P
  off : ∀ n i j, i < n → j < n → i ≠ j →
    ∫ t, L.noise U n i t * L.noise U n j t ∂P = 0

variable {L}

omit [IsProbabilityMeasure μ] in
theorem Band.moveRisk (B : L.Band U) (s : Sample P μ U) (n i : ℕ) (hi : i < n) :
    (∫ t, (L.move U n i t)^2 ∂P) ≤ B.chance n + P.real (B.bad n) := by
  let b := (B.bad n).indicator (fun _ => (1:ℝ))
  have ib : Integrable b P := (integrable_const _).indicator (B.mb n)
  have im := (B.markInt s n i).1
  have e : ∫ t, b t ∂P = P.real (B.bad n) := by
    exact integral_indicator_one (B.mb n)
  rw [← e,← (B.markInt s n i).2,← integral_add im ib]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (im.add ib)
  filter_upwards with t
  have h : (L.move U n i t)^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (L.moveUnit U n i t) 2
  change _ ≤ B.mark n i t + b t
  by_cases bad : t ∈ B.bad n
  · rw [show b t = 1 from Set.indicator_of_mem bad _]
    exact h.trans (le_add_of_nonneg_left (B.markNN n i t))
  rw [show b t = 0 from Set.indicator_of_notMem bad _,add_zero]
  by_cases ne : L.move U n i t = 0
  · simpa only [ne,zero_pow (by decide : 2 ≠ 0)] using B.markNN n i t
  rw [show B.mark n i t = 1 from Set.indicator_of_mem
    (show U i t ∈ near τ A.c (B.width n) from B.switch n i t hi bad ne) _]
  exact h

omit [IsProbabilityMeasure μ] in
theorem smallNoise (s : Sample P μ U) (B : L.Band U) (R : L.Residuals U) :
    Small P (L.noise U) := by
  let v := fun n => R.V * (B.chance n + P.real (B.bad n))
  have lim : Tendsto v atTop (𝓝 0) := by
    simpa only [add_zero,mul_zero] using! (B.mass.add B.rare).const_mul R.V
  have bd (n) : (∑ i ∈ Finset.range n, ∫ t, (L.noise U n i t)^2 ∂P) / n ≤ v n := by
    by_cases hn : n = 0
    · rw [hn,Nat.cast_zero,div_zero]
      exact mul_nonneg R.pos (add_nonneg measureReal_nonneg measureReal_nonneg)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
    have b (i) (hi : i ∈ Finset.range n) : (∫ t, (L.noise U n i t)^2 ∂P) ≤ v n :=
      (R.diag n i (Finset.mem_range.mp hi)).trans
        (mul_le_mul_of_nonneg_left (B.moveRisk s n i (Finset.mem_range.mp hi)) R.pos)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (n:ℝ)]
      using Finset.sum_le_sum b
  have eq (n) := orthogonalSum n (L.noise U n) (R.lp n) (R.off n)
  have mf := L.mf
  have mm := A.mm
  have mu := s.meas
  have mt := A.mt
  have ms := A.ms
  refine ⟨fun n i => by unfold noise move; fun_prop,?_,?_⟩
  · apply BLP.OOB.tail (L := fun n t => (scale (L.noise U) n t)^2)
      (fun _ _ => sq_nonneg _) (fun n => (eq n).1)
      (fun n => (eq n).2.le.trans (bd n)) lim
    intro ε p
    exact ⟨ε^2,by positivity,fun n t h => by simpa only [sq_abs] using pow_le_pow_left₀ p.le h 2⟩
  have nn (n t) : 0 ≤ square (L.noise U) n t := by unfold square scoreMean; positivity
  apply BLP.OOB.tail nn _ _ lim
  · intro ε p
    exact ⟨ε,p,fun n t h => by rwa [abs_of_nonneg (nn n t)] at h⟩
  · exact fun n => (integrable_finsetSum (Finset.range n)
      (fun i _ => (R.lp n i).integrable_sq)).div_const _
  intro n
  simp only [square,scoreMean]
  rw [integral_div,integral_finsetSum _ (fun i _ => (R.lp n i).integrable_sq)]
  exact bd n

end Selection

end
end CausalEconometrics.Gates
