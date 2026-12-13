import ProfileInference.PLRMoments

/-! A scalar validation discrepancy defined on the actual training block
and one fresh observation. The rule is unrestricted beyond the integrated
moment bounds. Training sets of different folds may overlap. -/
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

structure Rule (μ : Measure Z) (split : ℕ → ℕ → K) (k : K) where
  gap : ∀ n, (↥(training k split n) → Z) → Z → ℝ
  measurableGap : ∀ n, Measurable (Function.uncurry (gap n))
  r : ∀ n, (↥(training k split n) → Z) → ℝ
  b : ∀ n, (↥(training k split n) → Z) → ℝ
  nn : ∀ n t, 0 ≤ r n t ∧ 0 ≤ b n t
  bound : ∀ n t, MemLp (gap n t) 2 μ ∧
    (∫ z, (gap n t z)^2 ∂μ) ≤ r n t ∧ |∫ z, gap n t z ∂μ| ≤ b n t

namespace Rule
variable (L : Rule μ split k)

def row (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) (z : Z) :=
  if i ∈ testing k split n then L.gap n (block U (training k split n) t) z else 0

def discrepancy (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) := L.row U n i t (U i t)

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
    let train := block U (training k split n) t
    MemLp (L.row U n i t) 2 μ ∧
    (∫ z, (L.row U n i t z)^2 ∂μ) ≤ L.r n train ∧
    |∫ z, L.row U n i t z ∂μ| ≤ L.b n train := by
  intro train
  unfold row
  by_cases h : i ∈ testing k split n
  · simp only [h,ite_true]
    exact L.bound n train
  · simp only [h,ite_false,zero_pow (by decide : 2 ≠ 0),integral_zero,abs_zero]
    exact ⟨memLp_const _,L.nn n train⟩

def Rate (P : Measure Ω) (U : ℕ → Ω → Z) :=
  TendstoInMeasure P (fun (n : ℕ) t =>
    let train := block U (training k split n) t
    2*L.r n train + n*(L.b n train)^2) atTop 0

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
    (rate : L.Rate P U) :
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
    r := fun n t => L.r n (block U (training k split n) t)
    b := fun n t => L.b n (block U (training k split n) t)
    nn := ?_
    risk := ?_
    bias := ?_
    rate := rate }
  · intro n i
    unfold row
    by_cases h : i ∈ testing k split n
    · simp only [h,ite_true]
      have mg := (L.measurableGap n).comp
        ((measurableBlock s.meas (training k split n)).prodMap (s.meas i))
      exact mg
    · simp only [h,ite_false]
      exact measurable_const
  · exact fun n t => (L.nn n _).1
  · intro n t i
    exact le_trans (le_of_eq ((rows n i t).comp (show Measurable (fun x : ℝ => x^2)
      by fun_prop)).integral_eq) (L.rowMoments n i t).2.1
  · intro n t i
    rw [(rows n i t).integral_eq]
    exact (L.rowMoments n i t).2.2

end Rule
end
end CausalEconometrics.PLR
