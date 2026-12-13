import ProfileInference.PLRFolds

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.PLR
open Influence ATT CrossFit
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {x : Z → X}
variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U : ℕ → Ω → Z} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K}
variable {A Y : Regression μ x}

structure Predictor (R : Regression μ x) (split : ℕ → ℕ → K) (k : K) where
  pred : ∀ n, (↥(training k split n) → Z) → X → ℝ
  meas : ∀ n, Measurable (Function.uncurry (pred n))
  good : ∀ n t, Fit (pred n t)

def Predictor.error (L : Predictor A split k) (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  mse A (L.pred n (block U (training k split n) t))

omit [IsProbabilityMeasure P] in
theorem Predictor.measurableError (L : Predictor A split k) (s : Sample P μ U) (n : ℕ) :
    Measurable (L.error U n) := by
  have joint : Measurable (Function.uncurry (fun t z =>
      (L.pred n t (x z)-A.m (x z))^2)) :=
    (((L.meas n).comp (measurable_fst.prodMk (A.mx.comp measurable_snd))).sub
      (A.mm.comp (A.mx.comp measurable_snd))).pow_const 2
  exact (joint.stronglyMeasurable.integral_prod_right (ν := μ)).measurable.comp
    (measurableBlock s.meas (training k split n))

def productRule (L : Predictor A split k) (M : Predictor Y split k) :
    Rule μ split k where
  gap n t := change A Y (L.pred n t) (M.pred n t)
  measurableGap n := by
    have ml : Measurable (fun w : (↥(training k split n) → Z) × Z => L.pred n w.1 (x w.2)) :=
      (L.meas n).comp (measurable_fst.prodMk (A.mx.comp measurable_snd))
    have mm : Measurable (fun w : (↥(training k split n) → Z) × Z => M.pred n w.1 (x w.2)) :=
      (M.meas n).comp (measurable_fst.prodMk (A.mx.comp measurable_snd))
    exact (((A.my.comp measurable_snd).sub ml).mul ((Y.my.comp measurable_snd).sub mm)).sub
      ((productMeas A Y).comp measurable_snd)
  r n t := 2*(mse A (L.pred n t) + mse Y (M.pred n t))
  b n t := Real.sqrt (mse A (L.pred n t))*Real.sqrt (mse Y (M.pred n t))
  nn n t := by
    have e : 0 ≤ mse A (L.pred n t) := integral_nonneg fun _ => sq_nonneg _
    have g : 0 ≤ mse Y (M.pred n t) := integral_nonneg fun _ => sq_nonneg _
    constructor <;> positivity
  bound n t := ⟨changeLp A Y (L.good n t) (M.good n t),
    productRisk A Y (L.good n t) (M.good n t),productBias A Y (L.good n t) (M.good n t)⟩

/-- Both mean squared errors vanish. Their geometric mean is negligible
on the root-n scale. For a squared residual this is the treatment MSE. -/
structure Rates (P : Measure Ω) (U : ℕ → Ω → Z)
    (L : Predictor A split k) (M : Predictor Y split k) : Prop where
  left : TendstoInMeasure P (L.error U) atTop 0
  right : TendstoInMeasure P (M.error U) atTop 0
  product : TendstoInMeasure P (fun (n : ℕ) t => Real.sqrt n *
    (Real.sqrt (L.error U n t) * Real.sqrt (M.error U n t))) atTop 0

theorem Rates.rule {L : Predictor A split k} {M : Predictor Y split k}
    (s : Sample P μ U) (h : Rates P U L M) : (productRule L M).Rate P U := by
  have me := L.measurableError s
  have mg := M.measurableError s
  have sum : TendstoInMeasure P (fun n t => L.error U n t + M.error U n t) atTop 0 := by
    refine pairLimit h.left h.right ?_ ?_
    · intro n; exact (me n).add (mg n)
    filter_upwards with t
    intro i _ he hg
    simpa only [zero_add] using he.add hg
  change TendstoInMeasure P (fun (n : ℕ) t => 2*(2*(L.error U n t + M.error U n t)) +
    n*(Real.sqrt (L.error U n t)*Real.sqrt (M.error U n t))^2) atTop 0
  refine pairLimit sum h.product ?_ ?_
  · intro n
    exact (measurable_const.mul (measurable_const.mul ((me n).add (mg n)))).add
      (measurable_const.mul (((me n).sqrt.mul (mg n).sqrt).pow_const 2))
  filter_upwards with t
  intro i _ he hp
  have lim := ((he.const_mul 2).const_mul 2).add (hp.pow 2)
  rw [mul_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at lim
  apply lim.congr
  intro j
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

variable (L : ∀ k, Predictor A split k) (M : ∀ k, Predictor Y split k)

def evaluate (L : ∀ k, Predictor A split k) (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) :=
  let k := split n i
  if i < n then (L k).pred n (block U (training k split n) t) (x (U i t)) else A.m (x (U i t))

def cross (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) :=
  (A.y (U i t)-evaluate L U n i t)*(Y.y (U i t)-evaluate M U n i t)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem evaluateMeas (s : Sample P μ U) (n i : ℕ) : Measurable (evaluate L U n i) := by
  unfold evaluate
  by_cases h : i < n
  · simp only [h,ite_true]
    exact ((L (split n i)).meas n).comp ((measurableBlock s.meas _).prodMk
      (A.mx.comp (s.meas i)))
  · simp only [h,ite_false]
    exact A.mm.comp (A.mx.comp (s.meas i))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem crossMeas (s : Sample P μ U) (n i : ℕ) : Measurable (cross L M U n i) :=
  ((A.my.comp (s.meas i)).sub (evaluateMeas L s n i)).mul
    ((Y.my.comp (s.meas i)).sub (evaluateMeas M s n i))

omit [MeasurableSpace Ω] in
theorem crossMask (U : ℕ → Ω → Z) (k : K) :
    masked (fun n i _ => split n i) (fun i => product A Y ∘ U i) (cross L M U) k =
      (productRule (L k) (M k)).discrepancy U := by
  funext n i t
  by_cases h : split n i = k
  · subst k
    by_cases hi : i < n <;> simp [masked,Rule.discrepancy,Rule.row,testing,hi,productRule,
      change,working,product,residual,cross,evaluate]
  · simp [masked,h,Rule.discrepancy,Rule.row,testing]

theorem crossRates [Fintype K] (s : Sample P μ U) (r : ∀ k, Rates P U (L k) (M k)) :
    smallMean P (fun i => product A Y ∘ U i) (cross L M U) ∧
    smallSquare P (fun i => product A Y ∘ U i) (cross L M U) := by
  have val (k) : Validation P P P (masked (fun n i _ => split n i)
      (fun i => product A Y ∘ U i) (cross L M U) k) := by
    rw [crossMask]
    exact (productRule (L k) (M k)).validation s ((r k).rule s)
  exact foldRates val (fun i => (productMeas A Y).comp (s.meas i)) (crossMeas L M s)

end
end CausalEconometrics.PLR
