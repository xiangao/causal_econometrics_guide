import ProfileInference.BackdoorEquation
import ProfileInference.Equations

open MeasureTheory ProbabilityTheory Filter CausalEconometrics.Bootstrap CausalEconometrics.FrontDoor
open scoped Topology
namespace CausalEconometrics.Backdoor
noncomputable section

open Real CausalEconometrics.ProfileInference
open scoped Classical

/-- Penalize failed support. For fixed κ the rate on this penalty requires
the probability of a weak design to vanish, with no rate on that probability. -/
def tolerance (κ : ℝ) (x : ℕ → Obs) (n : ℕ) (d : Coef) :=
  if Design x n κ then loss x n d else 1

theorem fitRate {κ : ℝ} (pos : 0 < κ) {k : ℕ → ℕ} (inc : StrictMono k)
    {x : ℕ → ℕ → Obs} {d : ℕ → Coef}
    (tol : Tendsto (fun n => scale (k n) * tolerance κ (x n) (k n) (d n)) atTop (𝓝 0))
    (base : ∀ j, Tendsto (fun n => scale (k n) * eqMean (x n) (k n) 0 j) atTop (𝓝 0)) :
    Tendsto (fun n => scale (k n) * ‖d n‖) atTop (𝓝 0) := by
  have top := scaleTop.comp inc.tendsto_atTop
  have b : Tendsto (fun n => scale (k n) * loss (x n) (k n) 0) atTop (𝓝 0) := by
    have t := tendsto_finsetSum Finset.univ fun j _ => (base j).abs
    have nn (n) : |scale n| = scale n := abs_of_nonneg (Real.sqrt_nonneg _)
    simpa only [abs_zero,Finset.sum_const_zero,loss,Finset.mul_sum,abs_mul,nn] using t
  let a := fun n => tolerance κ (x n) (k n) (d n) + loss (x n) (k n) 0
  have l : Tendsto (fun n => scale (k n) * a n) atTop (𝓝 0) := by
    simpa only [a,mul_add,add_zero] using tol.add b
  have u := unscale (s := fun n => scale (k n)) top l
  have v := unscale (s := fun n => scale (k n)) top tol
  have hi := l.mul_const (2/κ)
  rw [zero_mul] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · exact Eventually.of_forall fun n => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  filter_upwards [u.eventually (gt_mem_nhds (half_pos pos)),
    v.eventually (gt_mem_nhds zero_lt_one)] with n small pass
  have ok : Design (x n) (k n) κ := by
    by_contra fail
    simp [tolerance,fail] at pass
  have e : a n = loss (x n) (k n) (d n) + loss (x n) (k n) 0 := by simp [a,tolerance,ok]
  have g := scoreBound ok (d n)
  rw [← e] at g
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← mul_div_assoc,le_div_iff₀ pos]
  nlinarith [mul_le_mul_of_nonneg_right small.le (norm_nonneg (d n))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : ℕ → Ω → Obs} {R : ℕ → ℕ → Ω → ℕ} {B : ℕ}
  {d : ℕ → World Ω B → Fin B → Coef}

structure Solver (P : Measure Ω) (R : ℕ → ℕ → Ω → ℕ) (U : ℕ → Ω → Obs)
    (d : ℕ → World Ω B → Fin B → Coef) : Prop where
  meas : ∀ n, Measurable (d n)
  check : ∃ κ : ℝ, 0 < κ ∧ ∀ i, TendstoInMeasure (repeated P B)
    (fun n z => scale n * tolerance κ (rows R U n z i) n (d n z i)) atTop 0

theorem Solver.accuracy (a : Solver P R U d) (h : Seeds P U)
    (r : Indices P R) (m : Model P (U 0)) : Accuracy P d := by
  obtain ⟨κ,pos,good⟩ := a.check
  have md (i : Fin B) (n) : Measurable (fun z => d n z i) :=
    (measurable_pi_apply i).comp (a.meas n)
  have sub (i : Fin B) (ns : ℕ → ℕ) (inc : StrictMono ns) :
      ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ᵐ z ∂repeated P B,
        Tendsto (fun n => scale (ns (t n)) * ‖d (ns (t n)) z i‖) atTop (𝓝 0) := by
    obtain ⟨s,hs,eq⟩ := ProfileInference.simultaneous _ _ (trueRate h r m i) ns inc
    obtain ⟨v,hv,tol⟩ := ((good i).comp (inc.comp hs).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨s ∘ v,hs.comp hv,?_⟩
    filter_upwards [eq,tol] with z e t
    exact fitRate pos (inc.comp (hs.comp hv)) (x := fun n => rows R U (ns (s (v n))) z i)
      (d := fun n => d (ns (s (v n))) z i) t (fun j => (e j).comp hv.tendsto_atTop)
  refine ⟨a.meas,?_,?_⟩
  · intro i
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      (md i n).aestronglyMeasurable)).mpr
    intro ns inc
    obtain ⟨t,ht,lim⟩ := sub i ns inc
    refine ⟨t,ht,?_⟩
    filter_upwards [lim] with z l
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (unscale (scaleTop.comp (inc.comp ht).tendsto_atTop) l)
  · intro i
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun n =>
      (measurable_const.mul ((md i n).norm.pow_const 2)).aestronglyMeasurable)).mpr
    intro ns inc
    obtain ⟨t,ht,lim⟩ := sub i ns inc
    refine ⟨t,ht,?_⟩
    filter_upwards [lim] with z l
    simpa only [Pi.mul_apply,mul_pow,scale,Real.sq_sqrt (Real.sqrt_nonneg _),root,Pi.zero_apply,
      zero_pow (by decide : 2 ≠ 0)] using l.pow 2

theorem fitted500 (h : Seeds P U) (r : Indices P R) (m : Model P (U 0))
    {b : ℕ → World Ω 500 → Fin 500 → Coef} (a : Solver P R U b) :
    Intervals500 (repeated P 500) 2 (fittedDraw R U aipw b)
      (gaussianReal 0 ((1 + exp (1/2))/2).toNNReal) :=
  backdoor500 h r m (a.accuracy h r m)

/-- Check the observed design and the sum of the five absolute mean scores.
No independence of the fit and its resample is needed. -/
def passes (κ : ℝ) (x : ℕ → Obs) (n : ℕ) (d : Coef) : Prop :=
  Design x n κ ∧ loss x n d ≤ 1 / Real.sqrt n

/-- A failed fit can return any measurable fallback. Only the probability
of a failed check must vanish for each resample. -/
theorem Solver.ofScoreCheck (meas : ∀ n, Measurable (d n)) {κ : ℝ} (pos : 0 < κ)
    (rare : ∀ i, Tendsto (fun n => repeated P B
      {z | ¬ passes κ (rows R U n z i) n (d n z i)}) atTop (𝓝 0)) :
    Solver P R U d := by
  refine ⟨meas,κ,pos,?_⟩
  intro i
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rare i)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [rootTolerance.eventually (gt_mem_nhds hε)] with n hn
  apply measure_mono
  intro z hz ok
  have hs : 0 ≤ scale n := Real.sqrt_nonneg _
  have hl : 0 ≤ loss (rows R U n z i) n (d n z i) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero, tolerance, if_pos ok.1,
    abs_of_nonneg (mul_nonneg hs hl)] at hz
  exact (not_lt.mpr (hz.trans (mul_le_mul_of_nonneg_left ok.2 hs))) hn

/-- The score and design checks imply the fixed-500 percentile limit.
This result does not assert that a deviance stopping rule passes them. -/
theorem checked500 (h : Seeds P U) (r : Indices P R) (m : Model P (U 0))
    {b : ℕ → World Ω 500 → Fin 500 → Coef} (meas : ∀ n, Measurable (b n))
    {κ : ℝ} (pos : 0 < κ)
    (rare : ∀ i, Tendsto (fun n => repeated P 500
      {z | ¬ passes κ (rows R U n z i) n (b n z i)}) atTop (𝓝 0)) :
    Intervals500 (repeated P 500) 2 (fittedDraw R U aipw b)
      (gaussianReal 0 ((1 + exp (1/2))/2).toNNReal) :=
  fitted500 h r m (Solver.ofScoreCheck meas pos rare)

end
end CausalEconometrics.Backdoor
