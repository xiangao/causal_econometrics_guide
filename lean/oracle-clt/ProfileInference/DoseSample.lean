import ProfileInference.DoseWindow

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace CausalEconometrics.ContinuousDiD
noncomputable section

variable {Ξ : Type} [MeasurableSpace Ξ] {P : Measure Ξ} [IsProbabilityMeasure P]
  {L : Measure Record} {X : ℕ → Ξ → Record}

structure Sample (P : Measure Ξ) (L : Measure Record) (X : ℕ → Ξ → Record) : Prop where
  meas : ∀ i, Measurable (X i)
  ind : Pairwise (fun i j => IndepFun (X i) (X j) P)
  law : ∀ i, IdentDistrib (X i) id P L

open Finset in
def noise (X : ℕ → Ξ → Record) (L : Measure Record)
    (f : ℕ → Record → ℝ) (p : ℕ → ℝ) (n : ℕ) (ω : Ξ) :=
  ((∑ i ∈ range n, f n (X i ω)) - n * ∫ z, f n z ∂L) / (n * p n)

open Finset in
theorem Sample.noiseLimit (s : Sample P L X) {f : ℕ → Record → ℝ} {p : ℕ → ℝ}
    (mf : ∀ n, Measurable (f n)) (m2 : ∀ n, MemLp (f n) 2 L)
    (large : Tendsto (fun n : ℕ => n * p n) atTop atTop)
    {C : ℝ} (bound : ∀ᶠ n in atTop, (∫ z, (f n z)^2 ∂L) ≤ C * p n) :
    TendstoInMeasure P (noise X L f p) atTop 0 := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have top := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C / ε^2)).div_atTop large)
  rw [ENNReal.ofReal_zero] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [bound,large.eventually (eventually_gt_atTop 0)] with n hn hp
  let Z (i : ℕ) := f n ∘ X i
  have dist (i) : IdentDistrib (Z i) (f n) P L := (s.law i).comp (mf n)
  have mom (i) : MemLp (Z i) 2 P := (dist i).symm.memLp_iff.mp (m2 n)
  have ind : Pairwise (fun i j => IndepFun (Z i) (Z j) P) :=
    fun _ _ ne => (s.ind ne).comp (mf n) (mf n)
  have e : (∫ ω, (∑ i ∈ range n, Z i) ω ∂P) = n * ∫ z, f n z ∂L := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (mom i).integrable (by norm_num))]
    simp [fun i => (dist i).integral_eq,nsmul_eq_mul]
  have v (i) : Var[Z i; P] ≤ C * p n := by
    apply le_trans (variance_le_expectation_sq (mom i).aestronglyMeasurable)
    have a := ((dist i).comp (show Measurable (fun x : ℝ => x^2) by fun_prop)).integral_eq
    exact a.trans_le hn
  have vtot : ∑ i ∈ range n, Var[Z i; P] ≤ (n:ℝ) * (C * p n) := by
    simpa [nsmul_eq_mul] using sum_le_sum (s := range n) (fun i _ => v i)
  have h := meas_ge_le_variance_div_sq (memLp_finsetSum' (range n) (fun i _ => mom i))
    (mul_pos hε hp)
  rw [e,IndepFun.variance_sum (fun i _ => mom i) (fun i _ j _ hi => ind hi)] at h
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro ω hw
    simp only [mem_ofPred_eq,Real.dist_eq,Pi.zero_apply,sub_zero,noise,abs_div,abs_of_pos hp,
      Finset.sum_apply,Z,Function.comp_apply] at hw ⊢
    exact (le_div_iff₀ hp).mp hw
  · apply le_trans (div_le_div_of_nonneg_right vtot (sq_nonneg _))
    change _ ≤ C / ε^2 / (n * p n)
    rw [mul_pow,show (n:ℝ)*(C*p n) = C*(n*p n) by ring]
    field_simp
    exact le_rfl

end
end CausalEconometrics.ContinuousDiD
