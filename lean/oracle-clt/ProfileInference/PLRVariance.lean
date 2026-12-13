import ProfileInference.PLRRatio

/-! The DoubleML variance is a raw second moment at the fitted slope,
divided by the square of the fitted Jacobian. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.PLR
open Influence ATT
noncomputable section
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
  {U : ℕ → Ω → Z}
variable {X : Z → ℝ} {F G : ℕ → ℕ → Ω → ℝ} {θ d : ℝ}

def meat (F G : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  scoreMean n (fun i => (score F G n i t)^2)

def sandwich (F G : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) := meat F G n t / (avg G n t)^2

def se (F G : ℕ → ℕ → Ω → ℝ) (n : ℕ) (t : Ω) :=
  Real.sqrt (sandwich F G n t / n)

theorem perturbation (a b c v : ℝ) (hv : |v| ≤ 1) :
    (a + b - c*v)^2 ≤ 2*a^2 + 4*(b^2 + c^2) := by
  have sq : (c*v)^2 ≤ c^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hv 2)
  nlinarith only [sq,sq_nonneg (a-(b-c*v)),sq_nonneg (b+c*v)]

namespace Equation

variable (h : Equation P μ U F G θ d X)
include h

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem scoreMeas (n i : ℕ) : Measurable (score F G n i) :=
  (h.mf n i).sub ((h.ratioMeas n).mul (h.mg n i))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem meatMeas (n : ℕ) : Measurable (meat F G n) := by
  have ms := h.scoreMeas
  unfold meat scoreMean
  fun_prop

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem sandwichMeas (n : ℕ) : Measurable (sandwich F G n) :=
  (h.meatMeas n).div ((h.avgMeas n).pow_const _)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem rowBound (n : ℕ) (t : Ω) :
    scoreMean n (fun i => (score F G n i t - X (U i t))^2) ≤
      2 * scoreMean n (fun i => (rows F G θ n i t - X (U i t))^2) +
        4*((equation F G θ n t)^2+(ratio F G n t-θ)^2) := by
  by_cases hn : n = 0
  · simp [hn,scoreMean]; positivity
  have hn' : (0:ℝ) < n := by positivity
  unfold scoreMean
  rw [div_le_iff₀ hn',add_mul,mul_assoc,div_mul_cancel₀ _ hn'.ne']
  have c (a : ℝ) : a * n = ∑ _i ∈ Finset.range n, a := by simp [mul_comm]
  rw [Finset.mul_sum,c,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have eq : score F G n i t - X (U i t) =
      (rows F G θ n i t - X (U i t)) + equation F G θ n t - (ratio F G n t-θ)*G n i t := by
    unfold score rows equation demean
    ring
  rw [eq]
  exact perturbation _ _ _ _ (h.unit n i t)

omit [IsProbabilityMeasure μ] in
theorem fittedRows (s : Sample P μ U) :
    smallSquare P (fun i => X ∘ U i) (score F G) := by
  have slope := rootSmall (T := fun n t => ratio F G n t - θ)
    (fun n => (h.ratioMeas n).sub measurable_const) (h.normal s)
  have eq := expansionConsistent s h.expansion
  have corr : TendstoInMeasure P (fun n t =>
      (equation F G θ n t)^2 + (ratio F G n t-θ)^2) atTop 0 := by
    refine pairLimit eq slope ?_ ?_
    · intro n
      exact ((h.expansion.mt n).pow_const 2).add
        (((h.ratioMeas n).sub measurable_const).pow_const 2)
    filter_upwards with t
    intro k _ he hs
    simpa using (he.pow 2).add (hs.pow 2)
  unfold smallSquare
  refine pairLimit h.expansion.rows corr ?_ ?_
  · intro n
    have ms := h.scoreMeas
    have mx := h.expansion.mx
    have mu := s.meas
    simp only [Function.comp_apply,scoreMean]
    fun_prop
  filter_upwards with t
  intro k _ he hc
  have lim := (he.const_mul 2).add (hc.const_mul 4)
  rw [mul_zero,mul_zero,add_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun j => by simp only [scoreMean]; positivity) (fun j => h.rowBound _ _)

theorem meatLimit (s : Sample P μ U) :
    TendstoInMeasure P (meat F G) atTop (fun _ => Var[X; μ]) := by
  have e := h.expansion
  have ms := e.mx.pow_const (2:ℕ)
  have law := ((s.law 0).identDistrib HasLaw.id).comp ms
  have raw := strong_law_ae_real (fun i t => (X (U i t))^2)
    (law.integrable_iff.mpr e.moment.integrable_sq)
    (fun i j ne => (s.ind.indepFun ne).comp ms ms)
    (fun i => ((s.law i).identDistrib (s.law 0)).comp ms)
  rw [variance_eq_sub e.moment,e.center,zero_pow (by decide : 2 ≠ 0),sub_zero]
  have id : (∫ t, X (U 0 t)^2 ∂P) = ∫ z, X z ^ 2 ∂μ := law.integral_eq
  rw [id] at raw
  apply fittedScoreVarianceLimit P _ _ _ _ (fun n => (h.meatMeas n).aestronglyMeasurable)
    raw (h.fittedRows s)
  intro n t
  simpa only [meat,scoreMean,Function.comp_apply,Finset.expect_eq_sum_div_card,Finset.card_range]
    using fittedScoreMomentBound (Finset.range n) (fun i => score F G n i t) (fun i => X (U i t))

theorem varianceLimit (s : Sample P μ U) :
    TendstoInMeasure P (sandwich F G) atTop (fun _ => Var[X; μ]/d^2) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
    (h.sandwichMeas n).aestronglyMeasurable)).2
  intro ns mono
  obtain ⟨a,ha,ea⟩ := ((h.meatLimit s).comp mono.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨b,hb,eb⟩ := (h.denom.comp
    (mono.tendsto_atTop.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨a ∘ b,ha.comp hb,?_⟩
  filter_upwards [ea,eb] with t hm hd
  exact (hm.comp hb.tendsto_atTop).div (hd.pow 2) (pow_ne_zero _ h.pos.ne')

end Equation
end
end CausalEconometrics.PLR
