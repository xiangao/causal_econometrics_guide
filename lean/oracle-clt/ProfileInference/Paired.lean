import ProfileInference.BootstrapLaw

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.Bootstrap
noncomputable section

variable {Ω S I : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Fintype I]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → S}

/-- One random input per participant. The same inputs generate the row
at sample size n and its limiting counterpart. -/
structure Seeds (P : Measure Ω) (U : ℕ → Ω → S) : Prop where
  meas : ∀ i, Measurable (U i)
  indep : iIndepFun U P
  ident : ∀ i, IdentDistrib (U i) (U 0) P P

def mean (U : ℕ → Ω → S) (v : S → I → ℝ) (n : ℕ) (ω : Ω) :=
  (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, v (U i ω)

def target (P : Measure Ω) (U : ℕ → Ω → S) (v : S → I → ℝ) :=
  ∫ ω, v (U 0 ω) ∂P

def fluct (U : ℕ → Ω → S) (v : S → I → ℝ) (p : I → ℝ) (n : ℕ) (ω : Ω) :=
  Real.sqrt n • (mean U v n ω - p)

/-- The triangular array can use any coupling that gives bounded rows
and almost sure convergence of one row. No rate is imposed on that convergence. -/
structure Paired (P : Measure Ω) (U : ℕ → Ω → S)
    (V : ℕ → S → I → ℝ) (v : S → I → ℝ) : Prop extends Seeds P U where
  measV : ∀ n, Measurable (V n)
  measv : Measurable v
  bound : ∃ C : ℝ, ∀ s, ‖v s‖ ≤ C ∧ ∀ n, ‖V n s‖ ≤ C
  close : ∀ᵐ ω ∂P, Tendsto (fun n => V n (U 0 ω)) atTop (𝓝 (v (U 0 ω)))

variable {V : ℕ → S → I → ℝ} {v : S → I → ℝ}

omit [Fintype I] [IsProbabilityMeasure P] in
theorem Seeds.meanMeas (h : Seeds P U) (mv : Measurable v) (n : ℕ) :
    Measurable (mean U v n) :=
  (Finset.measurable_fun_sum (Finset.range n) fun i _ => mv.comp (h.meas i)).const_smul (n:ℝ)⁻¹

theorem Seeds.vanishingVariance (h : Seeds P U) (X : ℕ → S → ℝ)
    (mx : ∀ n, Measurable (X n)) (mom : ∀ n, MemLp (X n ∘ U 0) 2 P)
    (small : Tendsto (fun n => Var[X n ∘ U 0; P]) atTop (𝓝 0)) :
    TendstoInMeasure P (fun (n : ℕ) ω => (Real.sqrt n)⁻¹ *
      ((∑ i ∈ Finset.range n, X n (U i ω)) - n * ∫ w, X n (U 0 w) ∂P)) atTop 0 := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have upper := ENNReal.tendsto_ofReal (small.div_const (ε^2))
  rw [zero_div,ENNReal.ofReal_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr pos
  let Y := fun i => X n ∘ U i
  have same (i) : IdentDistrib (Y i) (Y 0) P P := (h.ident i).comp (mx n)
  have mem (i) : MemLp (Y i) 2 P := (same i).symm.memLp_iff.mp (mom n)
  have exp : (∫ ω, (∑ i ∈ Finset.range n, Y i) ω ∂P) = n * ∫ ω, Y 0 ω ∂P := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (mem i).integrable (by norm_num))]
    simp [fun i => (same i).integral_eq,nsmul_eq_mul]
  have bound := meas_ge_le_variance_div_sq (memLp_finsetSum' (Finset.range n) (fun i _ => mem i))
    (mul_pos hs hε)
  rw [exp,IndepFun.variance_sum (fun i _ => mem i)
    (fun _ _ _ _ hij => (h.indep.indepFun hij).comp (mx n) (mx n))] at bound
  have eq : (∑ i ∈ Finset.range n, Var[Y i; P]) / (Real.sqrt n * ε)^2 =
      Var[Y 0; P] / ε^2 := by
    simp only [fun i => (same i).variance_eq,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_pow,Real.sq_sqrt pos.le]
    field_simp
  rw [eq] at bound
  refine (measure_mono ?_).trans bound
  intro ω hw
  simp only [Set.mem_ofPred_eq,Pi.zero_apply,sub_zero,Real.norm_eq_abs,abs_mul,abs_inv,
    abs_of_pos hs,Finset.sum_apply,Y,Function.comp_apply] at hw ⊢
  rwa [le_inv_mul_iff₀ hs] at hw

theorem Paired.targetLimit (h : Paired P U V v) :
    Tendsto (fun n => target P U (V n)) atTop (𝓝 (target P U v)) := by
  obtain ⟨C,hc⟩ := h.bound
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((h.measV n).comp (h.meas 0)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun ω => (hc (U 0 ω)).2 n) h.close

theorem Paired.small (h : Paired P U V v) (D : (I → ℝ) →L[ℝ] ℝ) :
    Tendsto (fun n => Var[fun ω => D (V n (U 0 ω)) - D (v (U 0 ω)); P]) atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := h.bound
  let X := fun n ω => D (V n (U 0 ω)) - D (v (U 0 ω))
  have mx (n) : Measurable (X n) := (D.continuous.measurable.comp ((h.measV n).comp
    (h.meas 0))).sub (D.continuous.measurable.comp (h.measv.comp (h.meas 0)))
  have lim : Tendsto (fun n => ∫ ω, (X n ω)^2 ∂P) atTop (𝓝 (∫ _ω, (0:ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (‖D‖ * C + ‖D‖ * C)^2)
      (fun n => ((mx n).pow_const 2).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with ω
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (D.le_of_opNorm_le_of_le le_rfl (hc _ |>.2 n))
          (D.le_of_opNorm_le_of_le le_rfl (hc _ |>.1)))) _
    · filter_upwards [h.close] with ω hw
      simpa [X] using ((D.continuous.continuousAt.tendsto.comp hw).sub_const
        (D (v (U 0 ω)))).pow 2
  rw [integral_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => variance_nonneg _ _) (fun n => variance_le_expectation_sq (mx n).aestronglyMeasurable)

theorem Seeds.projection (h : Seeds P U) (mv : Measurable v)
    {C : ℝ} (bound : ∀ s, ‖v s‖ ≤ C) (D : (I → ℝ) →L[ℝ] ℝ) (n : ℕ) (ω : Ω) :
    D (fluct U v (target P U v) n ω) = (Real.sqrt n)⁻¹ *
      ((∑ i ∈ Finset.range n, D (v (U i ω))) - n * ∫ w, D (v (U 0 w)) ∂P) := by
  have int : Integrable (fun w => v (U 0 w)) P := Integrable.of_bound
    (mv.comp (h.meas 0)).aestronglyMeasurable C (Eventually.of_forall fun _ => bound _)
  simp only [fluct,mean,target,map_smul,map_sub,map_sum,smul_eq_mul,D.integral_comp_comm int]
  by_cases hn : n = 0
  · simp [hn]
  have pos : 0 < (n:ℝ) := by positivity
  field_simp
  rw [Real.sq_sqrt pos.le]

def spread (P : Measure Ω) (U : ℕ → Ω → S) (v : S → I → ℝ) (D : (I → ℝ) →L[ℝ] ℝ) :=
  Var[fun ω => D (v (U 0 ω)); P].toNNReal

theorem Paired.linearLimit (h : Paired P U V v) (D : (I → ℝ) →L[ℝ] ℝ) :
    TendstoInDistribution (fun n ω => D (fluct U (V n) (target P U (V n)) n ω))
      atTop id (fun _ => P) (gaussianReal 0 (spread P U v D)) := by
  obtain ⟨C,hc⟩ := h.bound
  have mom (w : S → I → ℝ) (mw : Measurable w) (hw : ∀ s, ‖w s‖ ≤ C) :
      MemLp (fun ω => D (w (U 0 ω))) 2 P :=
    MemLp.of_bound (D.continuous.measurable.comp (mw.comp (h.meas 0))).aestronglyMeasurable
      (‖D‖ * C) (Eventually.of_forall fun _ => D.le_of_opNorm_le_of_le le_rfl (hw _))
  have mv := mom v h.measv (fun s => (hc s).1)
  have mV (n) := mom (V n) (h.measV n) (fun s => (hc s).2 n)
  have base := Influence.oracleATELimit P U h.indep h.ident (D ∘ v)
    (D.continuous.measurable.comp h.measv) _ rfl mv
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ base
  · have close := h.toSeeds.vanishingVariance (fun n s => D (V n s) - D (v s))
      (fun n => (D.continuous.measurable.comp (h.measV n)).sub
        (D.continuous.measurable.comp h.measv)) (fun n => (mV n).sub mv) (h.small D)
    convert close using 1
    funext n ω
    simp only [Pi.sub_apply,Function.comp_apply,h.toSeeds.projection (h.measV n)
      (fun s => (hc s).2 n) D,Finset.sum_sub_distrib,
      integral_sub ((mV n).integrable (by norm_num)) (mv.integrable (by norm_num))]
    ring
  · intro n
    exact (D.continuous.measurable.comp (((h.toSeeds.meanMeas (h.measV n) n).sub
      measurable_const).const_smul (Real.sqrt n))).aemeasurable

end
end CausalEconometrics.Bootstrap
