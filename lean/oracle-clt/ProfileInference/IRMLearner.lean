import ProfileInference.IRMClip

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.IRM
open ATT Influence CrossFit
noncomputable section
variable {X Z Ω K : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {δ : ℝ} {H : Population X μ δ} {J : Treated H} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}

structure Rule (X Z : Type*) [MeasurableSpace X] [MeasurableSpace Z]
    (split : ℕ → ℕ → K) (k : K) where
  pred : ∀ n, (↥(training k split n) → Z) → X → ℝ
  meas : ∀ n, Measurable (Function.uncurry (pred n))
  unit : ∀ n t x, pred n t x ∈ Set.Icc (0:ℝ) 1

def Rule.rev (Q : Rule X Z split k) : Rule X Z split k where
  pred n t x := 1-Q.pred n t x
  meas n := measurable_const.sub (Q.meas n)
  unit n t x := ⟨by linarith [(Q.unit n t x).2],by linarith [(Q.unit n t x).1]⟩

theorem Rule.fixed (Q : Rule X Z split k) (n t) : Measurable (Q.pred n t) :=
  (Q.meas n).comp (measurable_const.prodMk measurable_id)

def learner (H : Population X μ δ) (both : ∀ x, δ ≤ H.p x)
    (Q G : Rule X Z split k) : Learner H split k where
  q n t x := truncate δ (Q.pred n t x)
  f := G.pred
  mq n := clipMeas (Q.meas n)
  mf := G.meas
  good n t := by
    have h (x : X) : δ ≤ 1-δ := by linarith [both x,H.overlap x]
    refine ⟨clipMeas (Q.fixed n t),G.fixed n t,fun x => clipUnit _ H.pos (h x),?_,?_⟩
    · intro x
      linarith [(interval (Q.pred n t x) (h x)).2]
    exact (((Efficiency.mTest H).sub
      (Efficiency.testUnit (G.fixed n t) (G.unit n t))).comp H.mx).lp

def raw (H : Population X μ δ) (Q : Rule X Z split k) (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  H.mse (H.p - Q.pred n (block U (training k split n) t))

def out (H : Population X μ δ) (G : Rule X Z split k) (U : ℕ → Ω → Z) (n : ℕ) (t : Ω) :=
  H.mse (H.m - G.pred n (block U (training k split n) t))

omit [MeasurableSpace Ω] in
theorem propLe (both : ∀ x, δ ≤ H.p x) (Q G : Rule X Z split k)
    (U : ℕ → Ω → Z) (n t) : (learner H both Q G).propError U n t ≤ raw H Q U n t :=
  mseClip H both (Q.fixed n _) (Q.unit n _)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem reverseRaw (J : Treated H) (Q : Rule X Z split k) (U : ℕ → Ω → Z) :
    raw J.reverse Q.rev U = raw H Q U := by
  funext n t
  apply integral_congr_ae
  filter_upwards with z
  simp only [Pi.sub_apply,Treated.reverse,Rule.rev]
  ring

omit [IsProbabilityMeasure P] in
theorem accurate (both : ∀ x, δ ≤ H.p x) {Q G : ∀ k, Rule X Z split k}
    (r : ∀ k, PredictionRates P (raw H (Q k) U) (out H (G k) U)) :
    Accurate P U (fun k => learner H both (Q k) (G k)) := by
  intro k
  apply ratesClip (r k) _ (propLe both (Q k) (G k) U)
  intro n t
  exact integral_nonneg (fun _ => sq_nonneg _)

omit [IsProbabilityMeasure P] in
theorem reverseAccurate (J : Treated H) {Q G : ∀ k, Rule X Z split k}
    (r : ∀ k, PredictionRates P (raw H (Q k) U) (out J.reverse (G k) U)) :
    Accurate P U (fun k => learner J.reverse H.overlap (Q k).rev (G k)) := by
  apply accurate
  intro k
  rw [reverseRaw]
  exact r k

end
end CausalEconometrics.IRM
