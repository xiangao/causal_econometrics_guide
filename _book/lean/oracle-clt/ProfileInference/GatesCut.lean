import ProfileInference.GatesModel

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

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem avgMeas (n : ℕ) : Measurable (avg L.flag n) := by
  have mf := L.mf
  unfold avg scoreMean
  fun_prop

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem avgUnit (n : ℕ) (t : Ω) : avg L.flag n t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (L.unit n i t).1) (Nat.cast_nonneg _)
  by_cases hn : n = 0
  · simp [avg,scoreMean,hn]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
  apply (Finset.sum_le_sum (s := Finset.range n) (fun i _ => (L.unit n i t).2)).trans
  simp

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem moveUnit (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) : |L.move U n i t| ≤ 1 := by
  obtain ⟨lo,hi⟩ := L.unit n i t
  unfold move
  rcases A.binary (U i t) with e|e <;> rw [e,abs_le] <;> constructor <;> linarith

def cutoff (n i : ℕ) (t : Ω) := (L.cut n t-A.c)*(avg L.flag n t-L.flag n i t)
def massError (n _i : ℕ) (t : Ω) := A.c * (avg L.flag n t-A.p)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem cutoffBound (n : ℕ) (t : Ω) : square L.cutoff n t ≤ (L.cut n t-A.c)^2 := by
  have e (i) : (L.cutoff n i t)^2 ≤ (L.cut n t-A.c)^2 := by
    obtain ⟨a,b⟩ := L.unit n i t
    obtain ⟨c,d⟩ := L.avgUnit n t
    have le : |avg L.flag n t-L.flag n i t| ≤ 1 :=
      abs_le.mpr ⟨by linarith,by linarith⟩
    rw [cutoff,mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) le 2
  by_cases hn : n = 0
  · simp [square,scoreMean,hn]; positivity
  rw [square,scoreMean,div_le_iff₀ (by positivity : (0:ℝ) < n)]
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm (n:ℝ)]
    using Finset.sum_le_sum (s := Finset.range n) fun i _ => e i

omit [IsProbabilityMeasure μ] in
theorem smallCutoff : Small P L.cutoff := by
  have mf := L.mf
  have ma := L.avgMeas
  have mc := L.mc
  have m (n i) : Measurable (L.cutoff n i) := by unfold cutoff; fun_prop
  refine ⟨m,?_,?_⟩
  · have z : scale L.cutoff = 0 := by
      funext n t
      by_cases hn : n = 0
      · simp [scale,hn]
      simp only [scale,avg,scoreMean,cutoff,← Finset.mul_sum,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul,Pi.zero_apply]
      field_simp
      ring
    rw [z]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  apply pairLimit L.consistent L.consistent (fun n => by unfold square scoreMean; fun_prop)
  filter_upwards with t
  intro k _ ht _
  have up := ht.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
    (fun _ => by dsimp [square,scoreMean]; positivity) (fun _ => L.cutoffBound _ _)

omit [IsProbabilityMeasure μ] in
theorem smallMass : Small P L.massError := by
  have ma := L.avgMeas
  apply ofAbsolute (F := L.massError) (fun n _ => measurable_const.mul ((ma n).sub measurable_const))
  apply pairLimit L.calibration L.calibration (fun n => by
    unfold scoreMean massError
    fun_prop)
  filter_upwards with t
  intro k top h _
  have y := (h.const_mul A.c).abs
  rw [mul_zero,abs_zero] at y
  apply y.congr'
  filter_upwards [top.eventually (eventually_gt_atTop 0)] with j p
  simp only [massError,scoreMean,Finset.sum_const,Finset.card_range,nsmul_eq_mul,abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  field_simp

omit [IsProbabilityMeasure μ] in
theorem smallAdjust : Small P L.adjust := L.smallCutoff.add L.smallMass

end Selection

end
end CausalEconometrics.Gates
