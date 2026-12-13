import ProfileInference.Rates

/-! Integrate a validation bound over training draws. No uniform
integrability in the training sample is needed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.CrossFit
noncomputable section
variable {T V : Type*} [MeasurableSpace T] [MeasurableSpace V]
  {Q : Measure T} {R : Measure V} [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem conditionalMarkov {L : ℕ → T × V → ℝ} {B : ℕ → T → ℝ}
    (meas : ∀ n, Measurable (L n)) (nn : ∀ n z, 0 ≤ L n z)
    (int : ∀ n t, Integrable (fun v => L n (t,v)) R)
    (bound : ∀ n t, ∫ v, L n (t,v) ∂R ≤ B n t)
    (small : TendstoInMeasure Q B atTop 0) :
    TendstoInMeasure (Q.prod R) L atTop 0 := by
  rw [tendstoInMeasure_iff_dist]
  intro ε pos
  simp only [Real.dist_eq,Pi.zero_apply,sub_zero,abs_of_nonneg (nn _ _)]
  let bad := fun n => {z | ε ≤ L n z}
  have mb (n) : MeasurableSet (bad n) := measurableSet_le measurable_const (meas n)
  let tail := fun n t => R (Prod.mk t ⁻¹' bad n)
  change Tendsto (fun n => (Q.prod R) (bad n)) atTop (𝓝 0)
  by_contra fail
  obtain ⟨s,hs,freq⟩ := not_tendsto_iff_exists_frequently_notMem.mp fail
  obtain ⟨ns,mono,out⟩ := extraction_of_frequently_atTop freq
  obtain ⟨sub,_,ae⟩ := (small.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  let k := ns ∘ sub
  have every : ∀ᵐ t ∂Q, Tendsto (fun j => tail (k j) t) atTop (𝓝 0) := by
    filter_upwards [ae] with t ht
    change Tendsto (fun j => B (k j) t) atTop (𝓝 0) at ht
    have top := ENNReal.tendsto_ofReal (ht.div_const ε)
    rw [zero_div,ENNReal.ofReal_zero] at top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun _ => bot_le) (fun j => ?_)
    have mark := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun v => nn (k j) (t,v)) (int (k j) t) ε
    have le := (le_div_iff₀' pos).mpr (mark.trans (bound (k j) t))
    have u := ENNReal.ofReal_le_ofReal le
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at u
    exact u
  have lim := tendsto_lintegral_of_dominated_convergence
    (F := fun j => tail (k j)) (f := fun _ => 0) (fun _ => 1)
    (fun j => measurable_measure_prodMk_left (mb _))
    (fun j => Eventually.of_forall fun t => prob_le_one) (by simp) every
  simp only [lintegral_zero] at lim
  obtain ⟨j,hj⟩ := (lim.eventually hs).exists
  apply out (sub j)
  rw [Measure.prod_apply (mb _)]
  exact hj

/-- Both errors are scaled by the full sample size. Rows outside a
validation fold have zero discrepancy. -/
def loss (n : ℕ) (d : ℕ → ℝ) :=
  ((∑ i ∈ Finset.range n, d i)^2 + ∑ i ∈ Finset.range n, (d i)^2) / (n : ℝ)

omit [IsProbabilityMeasure R] in
theorem lossMoment (n : ℕ) (D : ℕ → V → ℝ) (r b : ℝ) (hr : 0 ≤ r)
    (mom : ∀ i, MemLp (D i) 2 R)
    (ind : Pairwise (fun i j => IndepFun (D i) (D j) R))
    (risk : ∀ i, ∫ v, D i v ^ 2 ∂R ≤ r)
    (bias : ∀ i, |∫ v, D i v ∂R| ≤ b) :
    Integrable (fun v => loss n (fun i => D i v)) R ∧
    (∫ v, loss n (fun i => D i v) ∂R) ≤ 2 * r + n * b^2 := by
  let s := Finset.range n
  have cross (i j) : Integrable (fun v => D i v * D j v) R :=
    (mom i).integrable_mul (mom j)
  have rows (i) : Integrable (fun v => ∑ j ∈ s, D i v * D j v) R :=
    integrable_finsetSum _ fun j _ => cross i j
  have quad := integrable_finsetSum s (fun i _ => rows i)
  have diag := integrable_finsetSum s (fun i _ => (mom i).integrable_sq)
  have eq (v) : loss n (fun i => D i v) =
      ((∑ i ∈ s, ∑ j ∈ s, D i v * D j v) + ∑ i ∈ s, D i v ^ 2) / n := by
    simp only [loss,s,sq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp_rw [eq]
  refine ⟨(quad.add diag).div_const _,?_⟩
  rw [integral_div,integral_add quad diag,
    integral_finsetSum s (fun i _ => rows i),
    integral_finsetSum s (fun i _ => (mom i).integrable_sq)]
  by_cases hn : n = 0
  · simp [hn]; positivity
  rw [div_le_iff₀ (by positivity : (0:ℝ) < n)]
  have row (i) (hi : i ∈ s) :
      (∫ v, ∑ j ∈ s, D i v * D j v ∂R) ≤ r + n * b^2 := by
    rw [integral_finsetSum s (fun j _ => cross i j)]
    calc
      _ ≤ ∑ j ∈ s, ((if i = j then r else 0) + b^2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split
        · subst j
          simp_rw [← sq]
          exact (risk i).trans (le_add_of_nonneg_right (sq_nonneg b))
        · rename_i ne
          rw [zero_add]
          change (∫ v, (D i * D j) v ∂R) ≤ b^2
          rw [(ind ne).integral_mul_eq_mul_integral
            (mom i).aestronglyMeasurable (mom j).aestronglyMeasurable]
          apply (le_abs_self _).trans
          rw [abs_mul,sq]
          exact mul_le_mul (bias i) (bias j) (abs_nonneg _) ((abs_nonneg _).trans (bias i))
      _ = _ := by simp [Finset.sum_add_distrib,hi,show s.card = n by simp [s]]
  apply (add_le_add (Finset.sum_le_sum row)
    (Finset.sum_le_sum (s := s) (fun i _ => risk i))).trans
  simp only [Finset.sum_const,nsmul_eq_mul,s,Finset.card_range]
  exact le_of_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- One fold has the law obtained by holding the training draw fixed and
evaluating independent validation subjects. The joint law is required
only within that fold. The validation errors may have different laws. -/
structure Validation (P : Measure Ω) (Q : Measure T) (R : Measure V)
    (d : ℕ → ℕ → Ω → ℝ) where
  D : ℕ → ℕ → T → V → ℝ
  joint : ∀ n i, Measurable (fun z : T × V => D n i z.1 z.2)
  law : ∀ n, IdentDistrib (fun ω i => d n i ω)
    (fun z : T × V => fun i => D n i z.1 z.2) P (Q.prod R)
  mom : ∀ n t i, MemLp (D n i t) 2 R
  ind : ∀ n t, Pairwise (fun i j => IndepFun (D n i t) (D n j t) R)
  r : ℕ → T → ℝ
  b : ℕ → T → ℝ
  nn : ∀ n t, 0 ≤ r n t
  risk : ∀ n t i, ∫ v, D n i t v ^ 2 ∂R ≤ r n t
  bias : ∀ n t i, |∫ v, D n i t v ∂R| ≤ b n t
  rate : TendstoInMeasure Q (fun (n : ℕ) t => 2 * r n t + n * b n t ^ 2) atTop 0

theorem Validation.limit {d : ℕ → ℕ → Ω → ℝ} (h : Validation P Q R d) :
    TendstoInMeasure P (fun n ω => loss n (fun i => d n i ω)) atTop 0 := by
  have ml (n) : Measurable (loss n) := by unfold loss; fun_prop
  let L := fun n (z : T × V) => loss n (fun i => h.D n i z.1 z.2)
  have ml' (n) : Measurable (L n) :=
    (ml n).comp (Measurable.of_eval (h.joint n))
  have nn (n z) : 0 ≤ L n z := by dsimp [L,loss]; positivity
  have lem (n t) := lossMoment n (fun i => h.D n i t) _ _ (h.nn n t)
    (h.mom n t) (h.ind n t) (h.risk n t) (h.bias n t)
  have lim := conditionalMarkov ml' nn (fun n t => (lem n t).1) (fun n t => (lem n t).2) h.rate
  rw [tendstoInMeasure_iff_dist] at lim ⊢
  intro ε pos
  apply (lim ε pos).congr
  intro n
  exact (((h.law n).comp (ml n)).measure_mem_eq
    (s := {x | ε ≤ dist x (0 : ℝ)}) (measurableSet_le measurable_const (by fun_prop))).symm

end
end CausalEconometrics.CrossFit
