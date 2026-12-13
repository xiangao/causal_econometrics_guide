import ProfileInference.PLRLearner

/-! Pooled (DML2) score equation with a random fitted denominator. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.PLR
open Influence ATT
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}
variable {X : Z → ℝ} {F G : ℕ → ℕ → Ω → ℝ} {θ d : ℝ}

def ratio (F G : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) := avg F n t / avg G n t

def equation (F G : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (t : Ω) :=
  avg F n t - θ*avg G n t

def rows (F G : ℕ → ℕ → Ω → ℝ) (θ : ℝ) (n i : ℕ) (t : Ω) :=
  demean F n i t - θ*demean G n i t

def score (F G : ℕ → ℕ → Ω → ℝ) (n i : ℕ) (t : Ω) :=
  F n i t - ratio F G n t*G n i t

structure Equation (P : Measure Ω) (μ : Measure Z) (U : ℕ → Ω → Z)
    (F G : ℕ → ℕ → Ω → ℝ) (θ d : ℝ) (X : Z → ℝ) : Prop where
  mf : ∀ n i, Measurable (F n i)
  mg : ∀ n i, Measurable (G n i)
  unit : ∀ n i t, |G n i t| ≤ 1
  pos : 0 < d
  denom : TendstoInMeasure P (avg G) atTop (fun _ => d)
  expansion : Expansion P μ U X (equation F G θ) (rows F G θ) 0

theorem rootSmall {T : ℕ → Ω → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (mt : ∀ n, Measurable (T n))
    (law : TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * T n t)
      atTop id (fun _ => P) ν) :
    TendstoInMeasure P T atTop 0 := by
  have small : TendstoInMeasure P (fun (n : ℕ) (_ : Ω) => (Real.sqrt n)⁻¹) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop)
  have prod := Bootstrap.smallProduct law (fun _ => measurable_const) small
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => (mt n).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := (prod.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub,inc,?_⟩
  filter_upwards [ae] with t he
  apply he.congr'
  filter_upwards [(mono.tendsto_atTop.comp inc.tendsto_atTop).eventually
    (eventually_gt_atTop 0)] with j hj
  change 0 < ns (sub j) at hj
  exact inv_mul_cancel_left₀ (by positivity : Real.sqrt (ns (sub j)) ≠ 0) _

omit [IsProbabilityMeasure μ] in
theorem expansionConsistent {T : ℕ → Ω → ℝ} (s : Sample P μ U)
    (h : Expansion P μ U X T F θ) :
    TendstoInMeasure P T atTop (fun _ => θ) := by
  have small := rootSmall (T := fun n t => T n t - θ)
    (fun n => (h.mt n).sub measurable_const) (h.limit s).2
  simpa only [tendstoInMeasure_iff_dist,Real.dist_eq,Pi.zero_apply,sub_zero] using small

namespace Equation
variable (h : Equation P μ U F G θ d X)
include h
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem avgMeas (n : ℕ) : Measurable (avg G n) := by
  have mg := h.mg
  unfold avg scoreMean
  fun_prop

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem ratioMeas (n : ℕ) : Measurable (ratio F G n) := by
  have mf := h.mf
  apply Measurable.div _ (h.avgMeas n)
  unfold avg scoreMean
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- The denominator is eventually positive on a further subsequence of
any subsequence. No positivity of the finite-sample denominator is assumed. -/
theorem normal (s : Sample P μ U) :
    TendstoInDistribution (fun (n : ℕ) t => Real.sqrt n * (ratio F G n t - θ))
      atTop id (fun _ => P) (gaussianReal 0
        ((Var[X; μ]).toNNReal / ⟨d^2,sq_nonneg d⟩)) := by
  let T := fun (n : ℕ) t => Real.sqrt n * equation F G θ n t
  have law := (h.expansion.limit s).2
  simp only [sub_zero] at law
  have zero : TendstoInMeasure P (T-T) atTop 0 := by
    rw [sub_self]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have scaled := fittedATTShareLimit P T T (avg G) d h.pos _ law zero h.denom
    law.forall_aemeasurable (fun n => (h.avgMeas n).aemeasurable)
  have mt (n) : Measurable (T n) := measurable_const.mul (h.expansion.mt n)
  have mr (n) := h.ratioMeas n
  have mg (n) := h.avgMeas n
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ scaled _ (fun n => by fun_prop)
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => by
    apply Measurable.aestronglyMeasurable
    simp only [Pi.sub_apply]; fun_prop)).2
  intro ns mono
  obtain ⟨sub,inc,ae⟩ := (h.denom.comp mono.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨sub,inc,?_⟩
  filter_upwards [ae] with t ha
  apply tendsto_const_nhds.congr'
  filter_upwards [ha.eventually (lt_mem_nhds h.pos)] with j hj
  change 0 < avg G (ns (sub j)) t at hj
  simp only [Pi.sub_apply,Pi.zero_apply,ratio,T,equation]
  field_simp
  ring

end Equation
end
end CausalEconometrics.PLR
