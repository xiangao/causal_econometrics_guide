import ProfileInference.IRMGrid

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace CausalEconometrics.IRM
open ATT Influence CrossFit
noncomputable section
variable {X Z Ω K : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure Z} [IsProbabilityMeasure μ] [IsProbabilityMeasure P]
  {δ : ℝ} {H : Population X μ δ} {J : Treated H} [DecidableEq K]
  {split : ℕ → ℕ → K} {k : K} {U : ℕ → Ω → Z}

variable [MeasurableSingletonClass X]

theorem atomRisk (H : Population X μ δ) {q : X → ℝ} (mq : Measurable q)
    (uq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) (w : X) :
    μ.real {z | H.x z = w} * (q w - H.p w)^2 ≤ H.mse (H.p-q) := by
  have m : MeasurableSet {z | H.x z = w} := H.mx (measurableSet_singleton w)
  rw [← smul_eq_mul, ← integral_indicator_const _ m]
  apply integral_mono ((integrable_const _).indicator m)
    (((Efficiency.pTest H).sub (Efficiency.testUnit mq uq)).comp H.mx).square
  intro z
  by_cases hz : z ∈ {z | H.x z = w}
  · rw [Set.indicator_of_mem hz]
    change H.x z = w at hz
    simp only [hz,sub_sq_comm (q w),le_refl]
  · rw [Set.indicator_of_notMem hz]
    exact sq_nonneg _

open Forest

def Fixed (S : Slice H) (Q : Rule X Z split k) :=
  ∀ n t, ∃ R : Ranger, Q.pred n t = R.predict ∘ S.features

omit [MeasurableSpace Ω] in
theorem forestFloor (S : Slice H) (cut : δ ≤ 0.01) (J : Treated H)
    (Q F : Rule X Z split k) (fixed : Fixed S Q) (U : ℕ → Ω → Z) :
    ∃ c : ℝ, 0 < c ∧ ∀ n t, c ≤ (learner H J.overlap Q F).propError U n t := by
  obtain ⟨ε,pos,gap⟩ := clippedGap S cut
  refine ⟨1/80000000 * ε^2,by positivity,?_⟩
  intro n t
  let b := block U (training k split n) t
  obtain ⟨R,e⟩ := fixed n b
  obtain ⟨i,j,hi,hj,d⟩ := gap R
  have g := (learner H J.overlap Q F).good n b
  have bound := atomRisk H g.mq g.prob (S.atom i j)
  rw [S.mass i j hi hj] at bound
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 1/80000000)) bound
  simp only [learner,e,Function.comp_apply]
  simpa only [sq_abs] using pow_le_pow_left₀ pos.le d 2

theorem noClippedRates (S : Slice H) (cut : δ ≤ 0.01) (J : Treated H)
    (Q F : Rule X Z split k) (fixed : Fixed S Q) (U : ℕ → Ω → Z) :
    ¬ PredictionRates P ((learner H J.overlap Q F).propError U) (out H F U) := by
  intro r
  obtain ⟨c,pos,bound⟩ := forestFloor S cut J Q F fixed U
  have lim := tendstoInMeasure_iff_dist.mp r.propensity c pos
  have bad (n : ℕ) : {t | c ≤ dist ((learner H J.overlap Q F).propError U n t)
      ((0 : Ω → ℝ) t)} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    simp only [Set.mem_ofPred_eq,Real.dist_eq,Pi.zero_apply,sub_zero]
    exact (bound n t).trans (le_abs_self _)
  simp only [bad,measure_univ] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)

theorem noIRMRates (S : Slice H) (cut : δ ≤ 0.01) (J : Treated H)
    (Q F : Rule X Z split k) (fixed : Fixed S Q) (U : ℕ → Ω → Z) :
    ¬ PredictionRates P (raw H Q U) (out H F U) := by
  intro r
  apply noClippedRates S cut J Q F fixed U (P := P)
  exact ratesClip r (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (propLe J.overlap Q F U)

end
end CausalEconometrics.IRM
