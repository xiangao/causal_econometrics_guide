import ProfileInference.RowExpansion

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap
open scoped Topology
namespace CausalEconometrics.FrontDoor
noncomputable section

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → S}
    {R : ℕ → ℕ → Ω → ℕ}

/-- For each positive sample size draw iid row indices, each with law
the uniform average of the first n point masses. The sample and each
refit will use separate copies of the probability space. -/
structure Indices (P : Measure Ω) (R : ℕ → ℕ → Ω → ℕ) : Prop where
  seeds : ∀ n, Seeds P (R n)
  uniform : ∀ n, 0 < n → ∀ g : ℕ → ℂ,
    (∫ w, g (R n 0 w) ∂P) = (∑ i ∈ Finset.range n, g i) / n

def pivot (R : ℕ → ℕ → Ω → ℕ) (x : ℕ → ℝ) (n : ℕ) (w : Ω) :=
  (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, dev x n (R n i w)

omit [IsProbabilityMeasure P] in
theorem Indices.power (r : Indices P R) (x : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    charFun (P.map (pivot R x n)) t = phi x n t ^ n := by
  have h := r.seeds n
  have md := measurable_of_countable (dev x n)
  unfold pivot
  rw [charFun_inv_sqrt_mul_sum (X := fun i w => dev x n (R n i w))
    (h.indep.comp (fun _ => dev x n) (fun _ => md)) (fun i => (h.ident i).comp md)]
  rw [charFun_apply_real,integral_map (show Measurable (fun w => dev x n (R n 0 w)) from md.comp (h.meas 0)).aemeasurable
    (by fun_prop)]
  have e := r.uniform n hn (fun i => Complex.exp (((Real.sqrt n)⁻¹ * t:ℝ) *
    (dev x n i:ℂ) * Complex.I))
  simp only [phi,Complex.ofReal_mul] at e ⊢
  exact congrArg (· ^ n) e

omit [IsProbabilityMeasure P] in
theorem averageLaw (h : Seeds P U) {f : S → ℝ} (mf : Measurable f)
    (hf : Integrable (fun w => f (U 0 w)) P) :
    ∀ᵐ w ∂P, Tendsto (avg (fun i => f (U i w))) atTop (𝓝 (∫ w, f (U 0 w) ∂P)) :=
  strong_law_ae_real (fun i w => f (U i w)) hf
    (fun _ _ ne => (h.indep.comp (fun _ => f) (fun _ => mf)).indepFun ne)
    (fun i => (h.ident i).comp mf)

/-- Conditional central limit theorem for ordinary iid row resampling.
The score may be continuous and unbounded. -/
theorem Indices.conditional (r : Indices P R) (h : Seeds P U)
    {f : S → ℝ} (mf : Measurable f) (mom : MemLp (fun w => f (U 0 w)) 3 P) :
    ∀ᵐ w ∂P, TendstoInDistribution (pivot R (fun i => f (U i w))) atTop id (fun _ => P)
      (gaussianReal 0 (Var[fun z => f (U 0 z); P]).toNNReal) := by
  have m2 : MemLp (fun w => f (U 0 w)) 2 P := mom.mono_exponent (by norm_num)
  have m3 : Integrable (fun w => |f (U 0 w)|^3) P := by
    simpa using (MemLp.integrable_norm_pow (p := 3) (by simpa using mom) (by decide) :
      Integrable (fun w => ‖f (U 0 w)‖^3) P)
  filter_upwards [averageLaw h mf (mom.integrable (by norm_num)),
    averageLaw h (f := fun s => f s ^ 2) (by fun_prop) m2.integrable_sq,
    averageLaw h (f := fun s => |f s|^3) (by fun_prop) m3] with w h1 h2 h3
  refine ⟨fun n => ?_,aemeasurable_id,?_⟩
  · exact (measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
      (measurable_of_countable (dev (fun i => f (U i w)) n)).comp ((r.seeds n).meas i))).aemeasurable
  · apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    change Tendsto (fun n => charFun (P.map (pivot R (fun i => f (U i w)) n)) t)
      atTop (𝓝 (charFun (Measure.map id _) t))
    rw [Measure.map_id,charFun_gaussianReal,Real.coe_toNNReal _ (variance_nonneg _ _),
      variance_eq_sub m2,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,← neg_div,← neg_mul]
    exact (empiricalLimit h1 h2 h3 t).congr'
      ((eventually_gt_atTop 0).mono fun _ hn => (r.power _ hn t).symm)

end
end CausalEconometrics.FrontDoor
