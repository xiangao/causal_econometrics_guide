import ProfileInference.ATTTarget

/-! Cross-fitted Chapter 8 estimator from training-block predictors.
All probabilities in the rate assumptions concern population prediction
errors for the learner, with the training observations random. -/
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
open Influence

variable (L : ∀ k, Learner H split k)

def fitted (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) :=
  let k := split n i
  let train := block U (training k split n) t
  let z := U i t
  if i < n then numerator (H.a z) (H.y z) ((L k).q n train (H.x z)) ((L k).f n train (H.x z))
  else H.oracle z

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem fittedChange (U : ℕ → Ω → Z) (n i : ℕ) (t : Ω) :
    fitted L U n i t - H.oracle (U i t) = (L (split n i)).discrepancy U n i t := by
  by_cases h : i < n <;>
    simp [fitted,Learner.discrepancy,Learner.row,testing,h,Learner.gap,diff,change,oracle]

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem maskedChange (U : ℕ → Ω → Z) (k : K) :
    masked (fun n i _ => split n i) (fun i => H.oracle ∘ U i) (fitted L U) k =
      (L k).discrepancy U := by
  funext n i t
  by_cases h : split n i = k
  · subst k
    simpa [masked] using fittedChange L U n i t
  · simp [masked,h,Learner.discrepancy,Learner.row,testing]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
theorem measurableFitted (s : Sample P μ U) (n i : ℕ) : Measurable (fitted L U n i) := by
  let k := split n i
  have mg := ((L k).measurableGap n).comp
    ((measurableBlock s.meas (training k split n)).prodMk (s.meas i))
  have mo := H.measurableOracle.comp (s.meas i)
  by_cases h : i < n
  · have eq : fitted L U n i = fun t =>
        (L k).gap n (block U (training k split n) t) (U i t) + H.oracle (U i t) := by
      funext t
      apply sub_eq_iff_eq_add.mp
      simpa [Learner.discrepancy,Learner.row,testing,h,k] using fittedChange L U n i t
    rw [eq]
    exact mg.add mo
  · unfold fitted
    simp only [h,ite_false]
    exact mo

/-- The actual fitted ratio and its centered standard error. The conditions
on nuisance estimation involve only the two regression risks and their
product. The split is fixed in advance and can vary with sample size. -/
theorem nuisanceInference [Fintype K] (s : Sample P μ U) (pos : 0 < H.fraction)
    (rates : ∀ k, PredictionRates P ((L k).propError U) ((L k).meanError U))
    (σ : NNReal) (sp : 0 < (σ : ℝ))
    (var : Var[H.score; μ] / H.fraction^2 = (σ : ℝ)^2)
    (z : ℝ) (hz : 0 ≤ z) :
    let A := fun i => H.a ∘ U i
    let F := fitted L U
    TendstoInMeasure P (fun n t => scoreSpread n (fun i => influence A F n i t))
      atTop (fun _ => (σ : ℝ)^2) ∧
    WaldLimits P (estimate A F) (fun n t => scoreSE n (fun i => influence A F n i t))
      H.target σ z := by
  intro A F
  let S := fun i => H.oracle ∘ U i
  have h := H.study s pos
  have val (k) : Validation P P P (masked (fun n i _ => split n i) S F k) := by
    dsimp only [S,F]
    rw [maskedChange]
    exact (L k).validation s (rates k)
  have mf := measurableFitted L s
  obtain ⟨r,e⟩ := foldRates val h.ms mf
  have eq : Var[centered A S H.target 0; P] = Var[H.score; μ] :=
    (((s.law 0).identDistrib HasLaw.id).comp H.measurableScore).variance_eq
  have scale : Var[centered A S H.target 0; P] / H.fraction^2 = (σ : ℝ)^2 := by
    rw [eq,var]
  have spread := h.varianceLimit mf r e
  rw [scale] at spread
  exact ⟨spread,h.inference mf r e σ sp scale z hz⟩

end
end CausalEconometrics.ATT
