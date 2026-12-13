import ProfileInference.ATTRates

/-! A learner can depend on all the observations outside its validation
fold. The two fitted regressions may use the same training set. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.ATT
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} {δ : ℝ}
open Population
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure P] {H : Population X μ δ}
variable [DecidableEq K] {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}
open CrossFit

structure Sample (P : Measure Ω) (μ : Measure Z) (U : ℕ → Ω → Z) : Prop where
  meas : ∀ i, Measurable (U i)
  ind : iIndepFun U P
  law : ∀ i, HasLaw (U i) μ P

structure Learner (H : Population X μ δ) (split : ℕ → ℕ → K) (k : K) where
  q : ∀ n, (↥(training k split n) → Z) → X → ℝ
  f : ∀ n, (↥(training k split n) → Z) → X → ℝ
  mq : ∀ n, Measurable (Function.uncurry (q n))
  mf : ∀ n, Measurable (Function.uncurry (f n))
  good : ∀ n t, H.Fit (q n t) (f n t)

namespace Learner
variable (L : Learner H split k)

def propError (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  H.mse (H.p - L.q n (block U (training k split n) t))

def meanError (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  H.mse (H.m - L.f n (block U (training k split n) t))

def gap (n : ℕ) (t : ↥(training k split n) → Z) (z : Z) := H.diff (L.q n t) (L.f n t) z

def row (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) (z : Z) :=
  if i ∈ testing k split n then L.gap n (block U (training k split n) t) z else 0

def discrepancy (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) := L.row U n i t (U i t)

omit [IsProbabilityMeasure μ] in
theorem measurableGap (n : ℕ) : Measurable (Function.uncurry (L.gap n)) := by
  have q : Measurable (fun w : (↥(training k split n) → Z) × Z => L.q n w.1 (H.x w.2)) := (L.mq n).comp (measurable_fst.prodMk (H.mx.comp measurable_snd))
  have f : Measurable (fun w : (↥(training k split n) → Z) × Z => L.f n w.1 (H.x w.2)) := (L.mf n).comp (measurable_fst.prodMk (H.mx.comp measurable_snd))
  have mx := H.mx
  have my := H.my
  have ma := H.ma
  have mp := H.mp
  have mm := H.mm
  unfold Function.uncurry gap diff change numerator
  fun_prop

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem measurableRow (n i : ℕ) (t : Ω) : Measurable (L.row U n i t) := by
  unfold row
  by_cases h : i ∈ testing k split n
  · simp only [h,ite_true]
    exact
      (L.measurableGap n).of_uncurry_left (x := block U (training k split n) t)
  · simp only [h,ite_false]
    exact measurable_const

omit [MeasurableSpace Ω] in
theorem rowMoments (n i : ℕ) (t : Ω) :
    MemLp (L.row U n i t) 2 μ ∧
    (∫ z, (L.row U n i t z)^2 ∂μ) ≤ riskBound δ (L.propError U n t) (L.meanError U n t) ∧
    |∫ z, L.row U n i t z ∂μ| ≤ biasBound δ (L.propError U n t) (L.meanError U n t) := by
  have good := L.good n (block U (training k split n) t)
  unfold row
  by_cases h : i ∈ testing k split n
  · simp only [h,ite_true]
    exact ⟨good.secondMoment.1,good.secondMoment.2,good.bias⟩
  · have pos := H.pos
    have nn (g : X → ℝ) : 0 ≤ H.mse g := integral_nonneg fun _ => sq_nonneg _
    have he : 0 ≤ L.propError U n t := nn _
    have hg : 0 ≤ L.meanError U n t := nn _
    simp only [h,ite_false,zero_pow (by decide : 2 ≠ 0),integral_zero,abs_zero]
    exact ⟨memLp_const _,by unfold riskBound; positivity,by unfold biasBound; positivity⟩

omit [IsProbabilityMeasure μ] in
/-- The errors computed on one sample have the joint law of the errors
computed with an independent copy supplying only the validation subjects. -/
theorem validationLaw (s : Sample P μ U) (n : ℕ) :
    IdentDistrib (fun t i => L.discrepancy U n i t)
      (fun w : Ω × Ω => fun i => L.row U n i w.1 (U i w.2)) P (P.prod P) := by
  let G := fun w : (↥(training k split n) → Z) × (↥(testing k split n) → Z) =>
    fun i => if hi : i ∈ testing k split n then L.gap n w.1 (w.2 ⟨i,hi⟩) else 0
  have mg : Measurable G := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ testing k split n
    · simp only [G,hi,dite_true]
      have proj : Measurable (fun w : (↥(training k split n) → Z) × (↥(testing k split n) → Z) =>
          (w.1,w.2 ⟨i,hi⟩)) := measurable_fst.prodMk
        ((measurable_pi_apply (⟨i,hi⟩ : ↥(testing k split n))).comp measurable_snd)
      have step := (L.measurableGap n).comp proj
      simpa only [Function.comp_def,Function.uncurry] using step
    · simp only [G,hi,dite_false]
      exact measurable_const
  have eq (t v : Ω) :
      G (block U (training k split n) t,block U (testing k split n) v) =
        fun i => L.row U n i t (U i v) := by
    funext i
    by_cases hi : i ∈ testing k split n <;> simp [G,hi,row,block]
  have law := (splitLaw s.meas s.ind k split n).comp mg
  simp only [Function.comp_def,eq] at law
  exact law

/-- The bounds and independence required by the general fold theorem now
follow from subject sampling and the two prediction errors. -/
def validation (s : Sample P μ U)
    (rate : PredictionRates P (L.propError U) (L.meanError U)) :
    Validation P P P (L.discrepancy U) := by
  have rows (n i : ℕ) (t : Ω) :
      IdentDistrib (fun v => L.row U n i t (U i v)) (L.row U n i t) P μ :=
    ((s.law i).identDistrib HasLaw.id).comp (L.measurableRow n i t)
  refine {
    D := fun n i t v => L.row U n i t (U i v)
    joint := ?_
    law := L.validationLaw s
    mom := fun n t i => (rows n i t).memLp_iff.mpr (L.rowMoments n i t).1
    ind := fun n t i j ne => (s.ind.indepFun ne).comp
      (L.measurableRow n i t) (L.measurableRow n j t)
    r := fun n t => riskBound δ (L.propError U n t) (L.meanError U n t)
    b := fun n t => biasBound δ (L.propError U n t) (L.meanError U n t)
    nn := ?_
    risk := ?_
    bias := ?_
    rate := rate.validation ?_ ?_ δ }
  · intro n i
    unfold row
    by_cases h : i ∈ testing k split n
    · simp only [h,ite_true]
      have mg := (L.measurableGap n).comp
        ((measurableBlock s.meas (training k split n)).prodMap (s.meas i))
      exact mg
    · simp only [h,ite_false]
      exact measurable_const
  · intro n t
    have pos := H.pos
    have nn (g : X → ℝ) : 0 ≤ H.mse g := integral_nonneg fun _ => sq_nonneg _
    have he : 0 ≤ L.propError U n t := nn _
    have hg : 0 ≤ L.meanError U n t := nn _
    unfold riskBound
    positivity
  · intro n t i
    exact le_trans (le_of_eq ((rows n i t).comp (show Measurable (fun x : ℝ => x^2)
      by fun_prop)).integral_eq) (L.rowMoments n i t).2.1
  · intro n t i
    rw [(rows n i t).integral_eq]
    exact (L.rowMoments n i t).2.2
  · intro n
    have me := measurableMSE H (g := fun t => H.p - L.q n t)
      ((H.mp.comp measurable_snd).sub (L.mq n))
    exact me.comp (measurableBlock s.meas _)
  · intro n
    have mg := measurableMSE H (g := fun t => H.m - L.f n t)
      ((H.mm.comp measurable_snd).sub (L.mf n))
    exact mg.comp (measurableBlock s.meas _)

end Learner
end
end CausalEconometrics.ATT
